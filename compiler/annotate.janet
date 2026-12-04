(import ./type-info :as types)

(defn- proc-all-vars [proc]
  (def res (array/concat @[] (proc :args) (proc :returns)))
  (if (proc :locals)
    (array/concat res (proc :locals))
    res))

# ------------- TYPE CHECKING & ANNOTATION ------------- #

(defn- new-scope [parent] @{:names @{} :parent parent})

(defn- lookup [scope name]
  (or (get (scope :names) name)
      (when (scope :parent) (lookup (scope :parent) name))))

(defn- resolve [scope ident]
  (def name (ident :value))
  (def decl (lookup scope name))
  (unless decl (errorf "Undeclared symbol `%s`" name))
  (put ident :decl decl)
  decl)

(defn- declare [scope decl]
  (def name (decl :name))
  (when (lookup scope name)
    (errorf "Redeclaration of symbol `%s`" name))
  (put (scope :names) name decl))

(defn- declare-all [scope decls]
  (each decl decls (declare scope decl)))

(def value-ops [:add :sub :and :or :xor]) # operators producing a value
(def- comparison-ops [:equ :neq :lt :le :gt :ge]) # *exclusive* condition operators

(defn- check-value-op [expr]
  (def op (expr :op))

  (cond
    (has-value? comparison-ops op)
    (errorf "Comparison `%V` is a condition and cannot be used as a value" op)

    (not (has-value? value-ops op))
    (errorf "Unknown operator `%V`" op)))

(defn- assignable? [expr]
  (case (expr :kind)
    :ident true
    :deref-ident true
    false))

(var- expect-expr-type nil) # expr, type -> whether type matches
(var- infer-expr-type nil)  # expr -> its type, or nil
(var- operand-type nil)     # binop -> common type of lhs,rhs, or nil

(set infer-expr-type
     (fn [scope expr]
       (case (expr :kind)
         :ident
         (let [decl (resolve scope expr)]
           (unless (= (decl :kind) :var)
             (errorf "Tried to use `%s` as a variable" (expr :value)))
           (put expr :type (decl :type))
           (decl :type))

         :num
         nil

         :binop
         (do
           (check-value-op expr)
           (def typ (operand-type scope expr))
           (when typ (put expr :type typ))
           typ)

         :deref-ident
         (let [what (expr :what)]
           (unless (= (what :kind) :ident)
             (errorf "Can only index an identifier for now"))
           (expect-expr-type scope (expr :idx) :byte)
           (def decl (resolve scope what))
           (def typ
             (case (decl :kind)
               :array (decl :type)
               :var   (if (= (decl :type) :address)
                        :byte
                        (errorf "Cannot index value of type %V" (decl :type)))
               (errorf "Cannot index value of kind %V" (decl :kind))))
           (put expr :type typ)
           typ)

         :addrof
         (let [what (expr :what)]
           (unless (= (what :kind) :ident)
             (errorf "Can only take the address of an identifier for now"))
           (resolve scope what)
           (put expr :type :address)
           :address)

         (errorf "Cannot infer type of expression `%q`" expr))))

(defn common-type [scope exprs what]
  (def types (map |(infer-expr-type scope $) exprs))
  (def known (filter identity types))
  (when (not (empty? known))
    (def type (first known))
    (each t known
      (unless (= t type)
        (errorf "Type mismatch for %s: %V vs %V" what type t)))
    (for i 0 (length exprs)
      (unless (types i)
        (expect-expr-type scope (exprs i) type)))
    type))

# (set operand-type
#      (fn [scope binop]
#        (def lhs (binop :lhs))
#        (def rhs (binop :rhs))
#        (def lhs-type (infer-expr-type scope lhs))
#        (def rhs-type (infer-expr-type scope rhs))
#        (cond
#          (and lhs-type rhs-type)
#          (do
#            (unless (= lhs-type rhs-type)
#              (errorf "Type missmatch for operator %V: %V vs %V"
#                      (binop :op) lhs-type rhs-type))
#            lhs-type)

#          lhs-type (do (expect-expr-type scope rhs lhs-type) lhs-type)
#          rhs-type (do (expect-expr-type scope lhs rhs-type) rhs-type)

#          nil)))

(set operand-type
     (fn [scope binop]
       (common-type scope [(binop :lhs) (binop :rhs)]
                    (string/format "operator %V" (binop :op)))))

(set expect-expr-type
     (fn [scope expr expected-type]
       (case (expr :kind)
         :num
         (do
           (def info (types/info expected-type))
           (unless info
             (errorf "Internal: expected-type is %q, not a known type" expected-type))
           (unless ((info :fits?) (expr :value))
             (errorf "Value %d doesn't fit in type %V" (expr :value) expected-type))
           (put expr :type expected-type)
           expected-type)

         :binop
         (do
           (check-value-op expr)
           (expect-expr-type scope (expr :lhs) expected-type)
           (expect-expr-type scope (expr :rhs) expected-type)
           (put expr :type expected-type)
           expected-type)

         (let [actual-type (infer-expr-type scope expr)]
           (unless (= expected-type actual-type)
             (pp expr)
             (errorf "Type missmatch: expected %V, got %V" expected-type actual-type))
           actual-type)

    # (errorf "Cannot type-check expression `%q`" expr)
         )))

(defn- expect-lvalue-type [scope expr expected-type]
  (unless (assignable? expr)
    (errorf "Expression `%q` is not a valid lvalue" expr))
  (def actual-type (infer-expr-type scope expr))
  (unless (= actual-type expected-type)
    (errorf "Expected lvalue of type %V, got %V" expected-type actual-type)))

(defn- check-cond [scope expr]
  (case (expr :kind)
    :binop
    (do
      (def op (expr :op))
      (cond
        (or (= op :cond-and) (= op :cond-or)) # joins two conditions
        (do
          (check-cond scope (expr :lhs))
          (check-cond scope (expr :rhs)))

        (has-value? comparison-ops op)
        (do
          (def typ (operand-type scope expr))
          (unless typ
            (errorf "Cannot determine the type of `%q`: both sides are constants" expr))
          (put expr :operand-type typ))

        (errorf "Expected a condition, got arithmetic operator `%V`" op)))
    :in
    (let [{:what what :lo lo :hi hi} expr
          typ (common-type scope [what hi lo] "`in`")]
      (unless typ
        (errorf "Cannot determine the type of `%q`: all parts are constants" expr))
      (when (and (= (lo :kind) :num) (= (hi :kind) :num) (> (lo :value) (hi :value)))
        (errorf "Empty range %d..%d" (lo :value) (hi :value)))
      (put expr :operand-type typ))

    (errorf "Expected a condition, got `%q`" expr))
  (put expr :type :cond))

(defn- verify-arity [what name expected got]
  (unless (= (length expected) (length got))
    (errorf "%s arity error in call to `%s`" what name)))

(defn- annotate-stmt [scope stmt]
  (case (stmt :kind)
    :set
    (let [lvalue (stmt :lvalue)]
      (unless (assignable? lvalue)
        (errorf "Expression `%q` is not a valid lvalue" lvalue))
      (expect-expr-type scope (stmt :rvalue) (infer-expr-type scope lvalue)))

    :call
    (let [target (stmt :target)
          name   (target :value)
          callee (resolve scope target)
          args   (stmt :args)
          dests  (stmt :into)]
      (unless (= (callee :kind) :proc)
        (errorf "`%s` is not a procedure" name))
      (verify-arity "argument" name (callee :args) args)
      (verify-arity "return" name (callee :returns) dests)
      (for i 0 (length args)
        (expect-expr-type scope (args i) (((callee :args) i) :type)))
      (for i 0 (length dests)
        (expect-lvalue-type scope (dests i) (((callee :returns) i) :type))))

    :return nil
    :break nil
    :next nil

    :if
    (do
      (each clause (stmt :clauses)
        (check-cond scope (clause :cond))
        (each sub-stmt (clause :body)
          (annotate-stmt scope sub-stmt)))
      (each sub-stmt (stmt :else)
        (annotate-stmt scope sub-stmt)))

    :while
    (do
      (check-cond scope (stmt :cond))
      (each sub-stmt (stmt :body)
        (annotate-stmt scope sub-stmt)))

    :loop
    (do
      (each sub-stmt (stmt :body)
        (annotate-stmt scope sub-stmt)))

    :increment
    (infer-expr-type scope (stmt :what))

    :decrement
    (infer-expr-type scope (stmt :what))

    (errorf "Unknown statement `%V`" (stmt :kind))))

(defn- check-init-element [scope expr typ]
  (unless (or (= (expr :kind) :num) (= (expr :kind) :addrof))
    (errorf "Initializer must be a constant (a literal or `&name`), got `%q`" expr))
  (expect-expr-type scope expr typ))

(defn- check-init [scope decl]
  (def init (decl :init))
  (def name (decl :name))
  (when (decl :extern)
    (errorf "`%s`: extern declarations cannot have an initializer" name))
  (when (decl :at)
    (errorf "`%s`: `at` and initializer are exclusive (for now?)" name))
  (case (decl :kind)
    :array
    (do
      (unless (= (init :kind) :array)
        (errorf "`%s` can only be initialized with array literal `[...]`" name))
      (def cnt (length (init :inits)))
      (when (and (decl :length) (not= (decl :length) cnt))
        (errorf "`%s` has length %d but the initializer has %d elements"
                name (decl :length) cnt))
      (when (decl :implicit-length)
        (put decl :length cnt))
      (each element (init :inits)
        (check-init-element scope element (decl :type))))
    :var
    (do
      (when (= (init :kind) :array) # FIXME: will break when new var type will be added
        (errorf "`%s` is not an array, but its initializer is an array literal" name))
      (check-init-element scope init (decl :type)))))

(defn- check-inits [scope decls]
  (each decl decls
    (when (decl :init) (check-init scope decl))))

(defn- annotate-proc [parent proc]
  (assert (= (proc :kind) :proc))

  (def scope (new-scope parent))

  (each d (proc-all-vars proc)
    (when (d :init)
      (errorf "`%s`: procedure variables cannot have initializers (for now :)" (d :name))))

  (when (some |($ :extern) (proc :args))
    (errorf "Procedure arguments cannot be `extern`"))
  (declare-all scope (proc :args))

  (when (some |($ :extern) (proc :returns))
    (errorf "Procedure returns cannot be `extern`"))
  (declare-all scope (proc :returns))

  (unless (proc :extern)
    (when (some |($ :extern) (proc :locals))
      (errorf "Procedure locals cannot be `extern`"))
    (declare-all scope (proc :locals))
    (each stmt (proc :body) (annotate-stmt scope stmt))))

(defn program [prog]
  (assert (= (prog :kind) :program))

  (def scope (new-scope nil))

  (declare-all scope (prog :globals))
  (each proc (prog :procs) (declare scope proc))
  (check-inits scope (prog :globals))
  (each proc (prog :procs) (annotate-proc scope proc))
  (each stmt (prog :body)  (annotate-stmt scope stmt))
  prog)
