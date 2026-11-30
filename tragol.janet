# ------------- LEXING ------------- #

(def- trivial-toks
  {":"   :colon         ";"   :semicolon   ","  :comma
   "="   :equals        "("   :left-paren  ")"  :right-paren
   "\\/" :logical-or    "/\\" :logical-and "["  :left-bracket
   "]"   :right-bracket "+"   :plus        "-"  :minus
   "(+)" :logical-xor   "&"   :addrof      "<>" :not-equals
   "<"   :less-than     ">"   :more-than})

(def- keywords
  {"proc"    :kw-proc    "is"        :kw-is
   "begin"   :kw-begin   "end"       :kw-end
   "set"     :kw-set     "returns"   :kw-returns
   "byte"    :kw-byte    "address"   :kw-address
   "program" :kw-program "at"        :kw-at
   "into"    :kw-into    "call"      :kw-call
   "return"  :kw-return  "of"        :kw-of
   "extern"  :kw-extern  "if"        :kw-if
   "then"    :kw-then    "else"      :kw-else
   "elsif"   :kw-else-if "while"     :kw-while
   "do"      :kw-do      "break"     :kw-break
   "next"    :kw-next    "increment" :kw-increment
   "loop"    :kw-loop})

(def- punct-strings (sort-by |(- (length $)) (keys trivial-toks)))

(def- lexer
  (peg/compile
   ~{:ws (+ (set " \t\r\n") (* "--" (any (if-not "\n" 1))))
     :punct  (/ (capture (choice ,;punct-strings))
                ,(fn [s] [(trivial-toks s)]))
     :word   (/ (capture (* (+ :a "_") (any (+ :w "_"))))
                ,(fn [w] (if-let [kw (keywords w)] [kw] [:ident w])))
     :number (/ (capture (* (some :d) (not :w)))
                ,(fn [n] [:num (scan-number n)]))
     :hex (/ (capture (* "$" (some :h) (not :w)))
             ,(fn [s] [:num (scan-number (string "0x" (string/slice s 1)))]))
     :token (/ (* ($) (+ :punct :word :hex :number)) ,(fn [p [k v]] [k v p]))
     :main   (* (any (* (any :ws) :token)) (any :ws) ($))}))

(defn lex [src]
  (def toks (peg/match lexer src))
  (def pos (array/pop toks))
  (if (< pos (length src))
    (errorf "Syntax error near %q" (string/slice src pos (min (length src) (+ pos 10))))
    (array/push toks [:eof])))

# ------------- PARSING ------------- #

(var- pos 0)
(var- toks nil)

(defn- peek [] (get toks pos))
(defn- kind [] (get (peek) 0))
(defn- at? [tag] (= (kind) tag))
(defn- next! [] (def t (toks pos)) (unless (at? :eof) (++ pos)) t)
(defn- accept [k] (when (at? k) (next!)))
(defn- expect [k]
  (if (at? k)
    (next!)
    (errorf "expected %v, got %v at offset %d" k (kind) ((toks pos) 2))))
(defn- expect-name [] ((expect :ident) 1))
(defn- expect-num [] ((expect :num) 1))

(defn- fail [what]
  (errorf "expected %s, got %v at offset %v" what (kind) ((toks pos) 2)))

(defn- expect-type []
  (case (kind)
    :kw-byte    (do (next!) :byte)
    :kw-address (do (next!) :address)
    (fail "type")))

# '(' item (sep item)* ')'
(defn- parse-list [item sep]
  (expect :left-paren)
  (def items @[])
  (unless (at? :right-paren)
    (array/push items (item))
    (while (accept sep)
      (array/push items (item))))
  (expect :right-paren)
  items)

(defn- parse-type []
  (cond
    (at? :num)
    (let [len (expect-num)
          _ (expect :kw-of)
          typ (expect-type)]
      @{:kind :array :length len :type typ})
    (accept :kw-extern)
    (let [typ (parse-type)]
         (put typ :extern true))
    (let [typ (expect-type)]
      @{:kind :var :type typ})))

(defn- parse-typed-name []
  (def name (expect-name))
  (expect :colon)
  (def typ (parse-type))
  (put typ :name name))

(defn- parse-var-decl []
  (def v (parse-typed-name))
  (when (accept :kw-at) (put v :at (expect-num)))
  (expect :semicolon)
  v)

(defn- parse-var-decls []            # for proc locals
  (def out @[])
  (while (not (at? :kw-begin))
    (array/push out (parse-var-decl)))
  out)

(def- binary-ops
  {:logical-or  {:bp 10 :op :or}   # weakest
   :logical-xor {:bp 15 :op :xor}
   :logical-and {:bp 20 :op :and}
   :less-than   {:bp 30 :op :lt}
   :less-equals {:bp 30 :op :lte}
   :more-than   {:bp 30 :op :gt}
   :more-equals {:bp 30 :op :gte}
   :equals      {:bp 30 :op :equ}
   :not-equals  {:bp 30 :op :nequ}
   :plus        {:bp 40 :op :add}
   :minus       {:bp 40 :op :sub}}) # strongest

(defn- parse-ident []
  @{:kind :ident :value (expect-name)})

(var- parse-deref-or-ident nil)

(defn parse-expr [&opt min-bp]
  (default min-bp 0)
  (var lhs
       (case (kind)
         :num        (let [t (next!)] @{:kind :num :value (t 1)})
         :ident      (parse-deref-or-ident)
         :left-paren (do (next!)
                         (def e (parse-expr 0))
                         (expect :right-paren)
                         e)
         :addrof (do (next!)
                     (def what (parse-deref-or-ident))
                     @{:kind :addrof :what what})
         (fail "expression")))
  (forever
    (def info (binary-ops (kind)))
    (when (or (nil? info) (< (info :bp) min-bp)) (break))
    (next!)
    (def rhs (parse-expr (+ (info :bp) 1)))
    (set lhs @{:kind :binop :op (info :op) :lhs lhs :rhs rhs}))
  lhs)

(set parse-deref-or-ident (fn []
  (def id (parse-ident))
  (if (at? :left-bracket)
    (do (next!)
        (def idx (parse-expr 0))
        (expect :right-bracket)
        @{:kind :deref-ident :what id :idx idx})
    id)))

(defn- parse-stmt-set []
  (expect :kw-set)
  (def lvalue (parse-deref-or-ident))
  (expect :equals)
  (def rvalue (parse-expr))
  (expect :semicolon)
  @{:kind :set :lvalue lvalue :rvalue rvalue})

(defn- parse-stmt-call []
  (expect :kw-call)
  (def target (parse-ident))
  (def args (if (at? :left-paren) (parse-list parse-expr :comma) @[]))
  (def into (if (accept :kw-into) (parse-list parse-ident :comma) @[]))
  (expect :semicolon)
  @{:kind :call :target target :args args :into into})

(var- parse-stmts nil)

(defn- parse-clause []
  (def cnd (parse-expr))
  (expect :kw-then)
  @{:cond cnd :body (parse-stmts)})

(defn- parse-stmt-if []
  (expect :kw-if)
  (def clauses @[(parse-clause)])
  (while (accept :kw-else-if)
    (array/push clauses (parse-clause)))
  (def else-body (if (accept :kw-else) (parse-stmts) @[]))
  (expect :kw-end)
  (expect :kw-if)
  (expect :semicolon)
  @{:kind :if :clauses clauses :else else-body})

(defn- parse-stmt-while []
  (expect :kw-while)
  (def cnd (parse-expr))
  (expect :kw-do)
  (def body (parse-stmts))
  (expect :kw-end)
  (expect :kw-while)
  (expect :semicolon)
  @{:kind :while :cond cnd :body body})

(defn- parse-stmt-loop []
  (expect :kw-loop)
  (def body (parse-stmts))
  (expect :kw-end)
  (expect :kw-loop)
  (expect :semicolon)
  @{:kind :loop :body body})

(defn parse-stmt-trivial [kw kind]
  (expect kw)
  (expect :semicolon)
  @{:kind kind})

(defn parse-stmt-increment []
  (expect :kw-increment)
  (def what (parse-expr))
  @{:kind :increment :what what})

(set parse-stmts (fn []
  (def stmts @[])
  (while (not (or (at? :kw-end) (at? :kw-else-if) (at? :kw-else)))
    (array/push stmts
                (case (kind)
                  :kw-set    (parse-stmt-set)
                  :kw-call   (parse-stmt-call)
                  :kw-if     (parse-stmt-if)
                  :kw-while  (parse-stmt-while)
                  :kw-return (parse-stmt-trivial :kw-return :return)
                  :kw-break  (parse-stmt-trivial :kw-break :break)
                  :kw-next   (parse-stmt-trivial :kw-next :next)
                  :kw-increment (parse-stmt-increment)
                  :kw-loop (parse-stmt-loop)
                  (fail "statement"))))
  stmts))

(defn- parse-proc []
  (expect :kw-proc)
  (def name (expect-name))
  (def args (if (at? :left-paren)
              (parse-list parse-typed-name :semicolon) @[]))
  (def returns (if (accept :kw-returns)
                 (parse-list parse-typed-name :semicolon) @[]))
  (def addr (when (accept :kw-at) (expect-num)))
  (expect :kw-is)

  (var decl @{:kind :proc :name name :at addr :args args :returns returns})

  (if-not (accept :kw-extern)
    (do (def locals (parse-var-decls))
        (expect :kw-begin)
        (def body (parse-stmts))
        (expect :kw-end)
        (expect :kw-proc)

        (put decl :locals locals)
        (put decl :body body))
    (put decl :extern true))

  (expect :semicolon)
  decl)

(defn- parse-decls []                # program level: vars and procs mixed
  (def globals @[])
  (def procs @[])
  (while (not (at? :kw-begin))
    (if (at? :kw-proc)
      (array/push procs (parse-proc))
      (array/push globals (parse-var-decl))))
  [globals procs])

(defn parse-program [tokens]
  (set toks tokens)
  (set pos 0)
  (expect :kw-program)
  (def name (expect-name))
  (def addr (when (accept :kw-at) (expect-num)))
  (expect :kw-is)
  (def [globals procs] (parse-decls))
  (expect :kw-begin)
  (def body (parse-stmts))
  (expect :kw-end)
  (expect :kw-program)
  (expect :semicolon)
  (expect :eof)
  @{:kind :program :name name :at addr
    :globals globals :procs procs :body body})

(def type-info
  {:byte    {:fits? (fn [v] (<= v 255))
             :size 1}
   :address {:fits? (fn [v] (<= v 65535))
             :size 2}})

# ------------- TYPE CHECKING & ANNOTATION ------------- #

(defn new-scope [parent] @{:names @{} :parent parent})

(defn lookup [scope name]
  (or (get (scope :names) name)
      (when (scope :parent) (lookup (scope :parent) name))))

(defn resolve [scope ident]
  (def name (ident :value))
  (def decl (lookup scope name))
  (unless decl (errorf "Undeclared symbol `%s`" name))
  (put ident :decl decl)
  decl)

(defn declare [scope decl]
  (def name (decl :name))
  (when (lookup scope name)
    (errorf "Redeclaration of symbol `%s`" name))
  (put (scope :names) name decl))

(defn declare-all [scope decls]
  (each decl decls (declare scope decl)))

(def- value-ops [:add :sub]) # operators producing a value
(def- comparison-ops [:equ :neq :lt :le :gt :ge]) # *exclusive* condition operators

(defn check-value-op [expr]
  (def op (expr :op))

  (cond
    (has-value? comparison-ops op)
    (errorf "Comparison `%V` is a condition and cannot be used as a value" op)

    (not (has-value? value-ops op))
    (errorf "Unknown operator `%V`" op)))

(defn assignable? [expr]
  (case (expr :kind)
    :ident true
    :deref-ident true
    false))

(var expect-expr-type nil) # expr, type -> whether type matches
(var infer-expr-type nil)  # expr -> its type, or nil
(var operand-type nil)     # binop -> common type of lhs,rhs, or nil

(set infer-expr-type (fn [scope expr]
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

(set operand-type
     (fn [scope binop]
       (def lhs (binop :lhs))
       (def rhs (binop :rhs))
       (def lhs-type (infer-expr-type scope lhs))
       (def rhs-type (infer-expr-type scope rhs))
       (cond
         (and lhs-type rhs-type)
         (do
           (unless (= lhs-type rhs-type)
             (errorf "Type missmatch for operator %V: %V vs %V"
                     (binop :op) lhs-type rhs-type))
           lhs-type)

         lhs-type (do (expect-expr-type scope rhs lhs-type) lhs-type)
         rhs-type (do (expect-expr-type scope lhs rhs-type) rhs-type)

         nil)))

(set expect-expr-type (fn [scope expr expected-type]
  (case (expr :kind)
    :num
    (do
      (def info (type-info expected-type))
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
        (errorf "Type missmatch: expected %V, got %V" expected-type actual-type))
      actual-type)

    # (errorf "Cannot type-check expression `%q`" expr)
    )))

(defn expect-lvalue-type [scope expr expected-type]
  (unless (assignable? expr)
    (errorf "Expression `%q` is not a valid lvalue" expr))
  (def actual-type (infer-expr-type scope expr))
  (unless (= actual-type expected-type)
    (errorf "Expected lvalue of type %V, got %V" expected-type actual-type)))

(defn check-cond [scope expr]
  (unless (= (expr :kind) :binop)
    (errorf "Expected a condition, got `%q`" expr))
  
  (def op (expr :op))
  (cond
    (or (= op :and) (= op :or)) # joins two conditions
    (do
      (check-cond scope (expr :lhs))
      (check-cond scope (expr :rhs)))
    
    (has-value? comparison-ops op)
    (do
      (def typ (operand-type scope expr))
      (unless typ
        (errorf "Cannot determine the type of `%q`: both sides are constants" expr))
      (put expr :operand-type typ))
    
    (errorf "Expected a condition, got arithmetic operator `%V`" op))
  (put expr :type :cond))

(defn verify-arity [what name expected got]
  (unless (= (length expected) (length got))
    (errorf "%s arity error in call to `%s`" what name)))

(defn annotate-stmt [scope stmt]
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

    (errorf "Unknown statement `%V`" (stmt :kind))))

(defn annotate-proc [parent proc]
  (assert (= (proc :kind) :proc))

  (def scope (new-scope parent))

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

(defn annotate-program [prog]
  (assert (= (prog :kind) :program))

  (def scope (new-scope nil))

  (declare-all scope (prog :globals))
  (each proc (prog :procs) (declare scope proc))
  (each proc (prog :procs) (annotate-proc scope proc))
  (each stmt (prog :body)  (annotate-stmt scope stmt))
  prog)

# ------------- CALLING CONVENTION ALLOCATION ------------- #

(defn eval-in-A? [expr a-var]
  (case (expr :kind)
    :num   true
    :ident (= (expr :value) a-var)
    :binop (let [op (expr :op)
                 l  (expr :lhs)
                 r  (expr :rhs)]
             (and (or (= op :add) (= op :sub))
                  (= (r :kind) :num)
                  (eval-in-A? l a-var)))
    false))

(defn mark-a-var [expr a-var]
  (when a-var
    (case (expr :kind)
      :ident (when (= (expr :value) a-var)
               (put expr :in :A))
      :binop (do (mark-a-var (expr :lhs) a-var)
                 (mark-a-var (expr :rhs) a-var))
      nil)))

(defn uses-var? [expr v]
  (case (expr :kind)
    :ident (= (expr :value) v)
    :binop (or (uses-var? (expr :lhs) v) (uses-var? (expr :rhs) v))
    false))

(defn try-convention-pure [proc]
  "Convention: <= 1 argument, <= 1 return argument (both of type `byte`), no locals, no temporary variables"
  (def args    (proc :args))
  (def returns (proc :returns))
  (when (> (length args)    1) (break nil))
  (when (> (length returns) 1) (break nil))
  (when (not (empty? (proc :locals))) (break nil))

  (when (and (= 1 (length args)) (not= :byte ((args 0) :type))) (break nil))
  (when (and (= 1 (length returns)) (not= :byte ((returns 0) :type))) (break nil))

  (def ret-name (if (= 1 (length returns)) ((returns 0) :name)))
  (var a-var    (if (= 1 (length args))    ((args 0) :name)))

  (var ok true)
  (each stmt (proc :body)
    (when ok
      (case (stmt :kind)
        :set
        (let [rhs (stmt :rvalue)
              lv  (stmt :lvalue)]
          (if (and a-var
                   (not= a-var (lv :value))
                   (not (uses-var? rhs a-var)))
            (set ok false)
            (if (eval-in-A? rhs a-var)
              (do (mark-a-var rhs a-var)
                  (put rhs :in :A)
                  (put lv  :in :A)
                  (set a-var (lv :value)))
              (set ok false))))

        :return
        (unless (or (nil? ret-name) (= a-var ret-name))
          (set ok false))

        (errorf "Classifier: unhandled statement %V" (stmt :kind)))))
  ok)

(defn classify-proc [proc]
  (cond
    (proc :extern)
    (put proc :convention :raw) # TODO: a better default mayhaps?

    (try-convention-pure proc)
    (do (put proc :convention :register)
        (put proc :arg-locations
             (if (empty? (proc :args))
               @[]
               @[@{:loc [:reg :A]}]))
        (put proc :return-locations
             (if (empty? (proc :returns))
               @[]
               @[@{:loc [:reg :A]}])))

    (put proc :convention :frame)))

(defn classify-conventions [prog]
  (each proc (prog :procs) (classify-proc proc))
  prog)

# ------------- CALL GRAPH ------------- #

(def main-node "<main>")

(defn build-call-graph [prog]
  (def graph @{})
  (defn ensure [n] (unless (graph n) (put graph n @[])))

  (ensure main-node)
  (each proc (prog :procs) (ensure (proc :name)))

  (defn scan-body [from body]
    (each stmt body
      (when (= (stmt :kind) :call)
        (def callee (get-in stmt [:target :decl :name]))
        (array/push (graph from) callee))))

  (scan-body main-node (prog :body))
  (each proc (prog :procs)
    (unless (proc :extern) (scan-body (proc :name) (proc :body))))

  graph)

(defn check-cycles [graph]
  (def state @{})                       # nil => unvisited, :on-stack, :done

  (defn visit [node path]
    (case (get state node)
      :done     nil
      :on-stack
      (let [start (find |(= $ node) path)
            cycle (array/slice path start)]
        (errorf "Recursion is forbidden: %s"
                (string/join (map string cycle) " -> ")))
      (do
        (put state node :on-stack)
        (array/push path node)
        (each callee (graph node) (visit callee path))
        (array/pop path)
        (put state node :done))))

  (each node (sorted (keys graph))
    (visit node @[])))

(defn compute-depths [graph root]
  (def callers @{})
  (each from (keys graph)
    (each callee (graph from)
      (unless (get callers callee) (put callers callee @[]))
      (array/push (callers callee) from)))

  (def depths @{})
  (each node (keys graph) (put depths node 0))

  (var changed true)
  (while changed
    (set changed false)
    (each node (keys graph)
      (each caller (get callers node @[])
        (def candidate (+ 1 (depths caller)))
        (when (> candidate (depths node))
          (put depths node candidate)
          (set changed true)))))

  depths)

# ------------- LABELING AND ADDRESSING ------------- #

(defn proc-all-vars [proc]
  (def res (array/concat @[] (proc :args) (proc :returns)))
  (if (proc :locals)
    (array/concat res (proc :locals))
    res))

(defn proc-frame-size [proc]
  (var n 0)
  (each decl (proc-all-vars proc)
    (unless (decl :at)
      (+= n ((type-info (decl :type)) :size))))
  n)

(defn decl-size [decl]
  (case (decl :kind)
    :array (* (decl :length) ((type-info (decl :type)) :size))
    ((type-info (decl :type)) :size)))

(defn assign-proc-labels [proc depth]
  (var off 0)
  (each decl (proc-all-vars proc)
    (put decl :size (decl-size decl))
    (if (decl :at)
      (put decl :label (string (proc :name) "_" (decl :name)))
      (do
        (put decl :label (string "frame_" depth "+" off))
        (+= off (decl :size))))))

(defn allocate-shared-frames [prog]
  (def graph (build-call-graph prog))
  (check-cycles graph)
  (def depths (compute-depths graph main-node))

  (def framed-procs (filter |(= :frame ($ :convention)) (prog :procs)))

  (def procs-by-depth @{})
  (each proc framed-procs
    (def depth (depths (proc :name)))
    (unless (get procs-by-depth depth) (put procs-by-depth depth @[]))
    (array/push (procs-by-depth depth) proc))

  (each depth (keys procs-by-depth)
    (each proc (procs-by-depth depth)
      (assign-proc-labels proc depth)))

  (def frames @[])
  (each depth (sorted (keys procs-by-depth))
    (var max-size 0)
    (each proc (procs-by-depth depth)
      (set max-size (max max-size (proc-frame-size proc))))
    (when (> max-size 0)
      (array/push frames @{:label (string "frame_" depth)
                           :size  max-size})))
  frames)

(defn assign-raw-labels [prog]
  (def raw-procs (filter |(= :raw ($ :convention)) (prog :procs)))
  (each proc raw-procs
    (each decl (proc-all-vars proc)
      (put decl :size (decl-size decl))
      (put decl :label (string (proc :name) "_" (decl :name))))))

(defn allocate-program [prog]
  (put prog :label (prog :name))

  (each proc (prog :procs)
    (put proc :label (proc :name)))

  (each decl (prog :globals)
    (put decl :label (decl :name))
    (put decl :size (decl-size decl)))

  (put prog :frames (allocate-shared-frames prog))
  (assign-raw-labels prog)
  prog)

# ------------- CODEGEN ------------- #

# [:org at] -> * = at
# [:label lbl] -> lbl
# [:equ label at] -> label = at
# [:res label size] -> label .fill size
# [instr :imp] -> instr
# [instr :imm val] -> instr #val
# [instr :abs val] -> instr val
# [instr :abs-y label] -> instr label,y
# [instr :abs-x label] -> instr label,x
# [instr :ind-y label] -> instr (label),y
# [instr :ind-x label] -> instr (label,x)

# TODO: make configurable
(def tragolptr0 {:name "tragolptr0" :address 0xFB})

(defn hi [labl] (string labl "+1"))
(defn label-of [e] (get-in e [:decl :label]))

(defn trivial? [expr]
  (case (expr :kind)
    :num true
    :ident true
    false))

(defn codegen [out & instr]
  (each i instr
    (each x i (when (nil? x) (errorf "nil operand in instruction `%q`" i))))
  (array/concat out instr))

(defn emit-copy16 [out src dst]
  (codegen out [:lda :abs src]      [:sta :abs dst]
               [:lda :abs (hi src)] [:sta :abs (hi dst)]))

(defn decl-operand [decl]
  [:abs (decl :label)])

(defn operand [expr]
  (case (expr :kind)
    :num [:imm (expr :value)]
    :ident (decl-operand (expr :decl))
    (errorf "`%q` is not a trivial expression" (expr :kind))))

(defn codegen-label [out node]
  (codegen out [:label (node :label)]))

(defn emit-save-expr [out expr]
  (unless (= :A (expr :in))
    (codegen out [:sta :abs (get-in expr [:decl :label])])))

(defn emit-save-slot [out labl]
  (codegen out [:sta :abs labl]))

(defn codegen-add [out operands]
  (codegen out [:clc :imp])
  (codegen out [:adc ;operands]))

(defn codegen-sub [out operands]
  (codegen out [:sec :imp])
  (codegen out [:sbc ;operands]))

(def binops
  {:add {:gen codegen-add :commutative true}
   :sub {:gen codegen-sub :commutative false}})

(var emit-expr-value nil)

(defn emit-expr-value-binop [out expr]
  (def op (binops (expr :op)))
  (def lhs (expr :lhs))
  (def rhs (expr :rhs))

  (cond
    (trivial? rhs)
    (do (emit-expr-value out lhs) # ex. (b * c) + a
        ((op :gen) out (operand rhs)))

    (and (op :commutative) (trivial? lhs)) # ex. a + (b * c)
    (do (emit-expr-value out rhs) # swap sides
        ((op :gen) out (operand lhs)))

    (errorf "Expression too complex; split it into two statements pls")))

(defn emit-deref-setup [out expr]
  (def decl ((expr :what) :decl))
  (if (trivial? (expr :idx))
    (codegen out [:ldy ;(operand (expr :idx))])
    (do (emit-expr-value out (expr :idx)) (codegen out [:tay :imp])))
  (when (= :var (decl :kind))
    (emit-copy16 out (decl :label) (tragolptr0 :name)))
  decl)

(defn deref-operand [decl]
  (case (decl :kind)
    :array [:abs-y (decl :label)]
    :var [:ind-y (tragolptr0 :name)]
    (errorf "Cannot dereference declaration of kind %V" (decl :kind))))

(defn emit-load-deref [out expr]
  (codegen out [:lda ;(deref-operand (emit-deref-setup out expr))]))

(defn emit-store-deref [out lvalue rvalue]
  (def decl ((lvalue :what) :decl))
  (def idx (lvalue :idx))
  (emit-expr-value out rvalue)
  (cond
    (and (= :array (decl :kind)) (trivial? idx))
    (codegen out [:ldy ;(operand idx)] [:sta :abs-y (decl :label)])

    (trivial? rvalue) # doesn't need stack
    (do (emit-deref-setup out lvalue)
        (emit-expr-value out rvalue)
        (codegen out [:sta ;(deref-operand decl)]))

    (do (codegen out [:pha :imp])
        (emit-deref-setup out lvalue)
        (codegen out [:pla :imp])
        (codegen out [:sta ;(deref-operand decl)]))))

(set emit-expr-value
     (fn [out expr]
       (case (expr :kind)
         # TODO: join using `trivial?`
         :ident (unless (= :A (expr :in))
                  (codegen out [:lda ;(operand expr)]))
         :num (unless (= :A (expr :in))
                (codegen out [:lda ;(operand expr)]))

         :binop
         (emit-expr-value-binop out expr)

         :deref-ident
         (emit-load-deref out expr)

         :addrof
         (errorf "& is only supported for right-hand-side of `set` (for now?)")

         (errorf "Cannot generate expression `%q`" (expr :kind)))))

(defn codegen-stmt-return [out stmt] (codegen out [:rts :imp]))

(defn emit-store-imm16 [out v dst]
  (codegen out [:lda :imm (string "<" v)] [:sta :abs dst]
               [:lda :imm (string ">" v)] [:sta :abs (hi dst)]))

(defn emit-store-address [out expr dst]
  (case (expr :kind)
    :ident  (emit-copy16 out (label-of expr) dst)
    :addrof (emit-store-imm16 out (label-of (expr :what)) dst)
    :num    (emit-store-imm16 out (expr :value) dst)
    (errorf "Cannot use `%q` as an expression of type `address`" (expr :kind))))

(defn codegen-arg [out arg param]
  # (pp [out arg param])
  (case (param :type)
    :address (emit-store-address out arg (param :label))
    :byte (do (emit-expr-value out arg)
              (emit-save-slot out (param :label)))
    (errorf "Unknown type `%V`" (param :type))))

(defn register-pass-args [out stmt callee]
  (assert (<= (length (stmt :args)) 1))
  (each arg (stmt :args)
    (emit-expr-value out arg)))

(defn register-take-returns [out stmt callee]
  (each dst (stmt :into)
    (emit-save-expr out dst)))

(defn slot-pass-args [out stmt callee]
  (for i 0 (length (stmt :args))
    (codegen-arg out ((stmt :args) i) ((callee :args) i))))

(defn slot-take-returns [out stmt callee]
  (for i 0 (length (stmt :into))
    (let [dst ((stmt :into) i)
          ret ((callee :returns) i)]
      (case (ret :type)
        :address
        (do (emit-copy16 out (ret :label) (get-in dst [:decl :label])))
        (do (codegen out [:lda :abs (ret :label)])
            (emit-save-expr out dst))))))

(def conventions
  {:register {:pass-args register-pass-args :take-returns register-take-returns}
   :frame    {:pass-args slot-pass-args     :take-returns slot-take-returns}
   :raw      {:pass-args slot-pass-args     :take-returns slot-take-returns}})

(defn codegen-stmt-call [out stmt]
  (def callee (get-in stmt [:target :decl]))
  (def cc (or (conventions (callee :convention))
              (errorf "Unknown calling convention: `%V`" (callee :convention))))
  ((cc :pass-args) out stmt callee)
  (codegen out [:jsr :abs (callee :label)])
  ((cc :take-returns) out stmt callee))

(defn codegen-stmt-set [out stmt]
  (def lvalue (stmt :lvalue))
  (def rvalue (stmt :rvalue))

  (cond
    (and (= (lvalue :kind) :ident)
         (= :address (get-in lvalue [:decl :type])))
    (emit-store-address out rvalue (label-of lvalue))

    (= (lvalue :kind) :ident)
    (do (emit-expr-value out rvalue)
        (emit-save-expr out lvalue))

    (= (lvalue :kind) :deref-ident)
    (emit-store-deref out lvalue rvalue)

    (errorf "Cannot assign to `%q`" lvalue)))

(var codegen-block nil)

(var label-n 0)
(defn fresh-label [hint]
  (set label-n (inc label-n))
  (string "l_" hint "_" label-n))

(defn emit-cmp-jump [out op sense labl]
  (defn j [mnemonic target] (codegen out [mnemonic :abs target]))
  (case op
    :equ (j (if sense :beq :bne) labl)
    :neq (j (if sense :bne :beq) labl)
    :lt  (j (if sense :bcc :bcs) labl)
    :ge  (j (if sense :bcs :bcc) labl)
    (:le :gt) # TODO: emit warning, that this is sub-optimal on 6502
    (if (= sense (= op :le))
      (do (j :bcc labl) (j :beq labl))
      (let [skip (fresh-label "skip")]
        (j :beq skip) (j :bcs labl)
        (codegen out [:label skip])))
    (errorf "Unknown comparison `%V`" op)))

(defn emit-comparison [out expr sense labl]
  (emit-expr-value out (expr :lhs))
  (codegen out [:cmp ;(operand (expr :rhs))])
  (emit-cmp-jump out (expr :op) sense labl))

(defn emit-jump-if [out expr sense labl]
  (case (expr :op)
    :and (if sense
           (let [skip (fresh-label "skip")]
             (emit-jump-if out (expr :lhs) false skip)
             (emit-jump-if out (expr :rhs) true labl)
             (codegen out [:label skip]))
           (do (emit-jump-if out (expr :lhs) false labl)
               (emit-jump-if out (expr :rhs) false labl)))
    :or (if sense
          (do (emit-jump-if out (expr :lhs) true labl)
              (emit-jump-if out (expr :rhs) true labl))
          (let [skip (fresh-label "skip")]
            (emit-jump-if out (expr :lhs) true skip)
            (emit-jump-if out (expr :rhs) false labl)
            (codegen out [:label skip])))
    (emit-comparison out expr sense labl)))

(defn ends-with-jump? [body]
  (and (not (empty? body))
       (has-value? [:return :break :next] ((last body) :kind))))

(defn codegen-stmt-if [out stmt]
  (def end (fresh-label "endif"))
  (def last-i (dec (length (stmt :clauses))))
  (def else-body (stmt :else))
  (def has-else? (and else-body (not (empty? else-body))))
  (eachp [i clause] (stmt :clauses)
    (def nxt (fresh-label "next"))
    (emit-jump-if out (clause :cond) false nxt)
    (codegen-block out (clause :body))
    (when (and (or (< i last-i) has-else?)
               (not (ends-with-jump? (clause :body))))
      (codegen out [:jmp :abs end])) # TODO: `BRA`? Or maybe a higher level IR, and IR optimization
    (codegen out [:label nxt]))
  (when has-else? (codegen-block out else-body))
  (codegen out [:label end]))

(defn codegen-stmt-while [out stmt]
  (def top (fresh-label "while"))
  (def end (fresh-label "endwhile"))
  (codegen out [:label top])
  (emit-jump-if out (stmt :cond) false end)
  (with-dyns [:loop {:break end :next top}]
    (codegen-block out (stmt :body)))
  (unless (ends-with-jump? (stmt :body))
    (codegen out [:jmp :abs top]))
  (codegen out [:label end]))

(defn codegen-stmt-break [out stmt]
  (def looop (or (dyn :loop) (errorf "`break` outside of a loop")))
  (codegen out [:jmp :abs (looop :break)]))

(defn codegen-stmt-next [out stmt]
  (def looop (or (dyn :loop) (errorf "`next` outside of a loop")))
  (codegen out [:jmp :abs (looop :next)]))

(defn codegen-stmt-loop [out stmt]
  (def top (fresh-label "loop"))
  (def end (fresh-label "endloop"))
  (codegen out [:label top])
  (with-dyns [:loop {:break end :next top}]
    (codegen-block out (stmt :body)))
  (codegen out [:jmp :abs top])
  (codegen out [:label end]))

(defn codegen-stmt [out stmt]
  (case (stmt :kind)
    :set    (codegen-stmt-set out stmt)
    :call   (codegen-stmt-call out stmt)
    :return (codegen-stmt-return out stmt)
    :if     (codegen-stmt-if out stmt)
    :while  (codegen-stmt-while out stmt)
    :loop  (codegen-stmt-loop out stmt)
    :break  (codegen-stmt-break out stmt)
    :next   (codegen-stmt-next out stmt)
    (errorf "Cannot generate statement `%V`" (stmt :kind))))

(set codegen-block
     (fn [out body]
       (each stmt body
         (codegen-stmt out stmt))))

(defn codegen-proc [out proc]
  (unless (proc :extern)
    (when-let [at (proc :at)] (codegen out [:org at]))
    (codegen-label out proc)
    (each stmt (proc :body) (codegen-stmt out stmt))))

(defn codegen-program [prog]
  (def equates     @[]) # constants: label = value
  (def main-body   @[])
  (def procs       @[])
  (def vars        @[]) # variables: label .fill size
  (def fixed-procs @[]) # `proc` with `at`

  (codegen equates [:equ (tragolptr0 :name) (tragolptr0 :address)])

  (each decl (prog :globals)
    (unless (decl :extern)
      (if (decl :at)
        (codegen equates [:equ (decl :label) (decl :at)])
        (codegen vars    [:res (decl :label) (decl :size)]))))

  (each proc (prog :procs)
    (each decl (proc-all-vars proc)
      (when (decl :at)
        (codegen equates [:equ (decl :label) (decl :at)]))))

  (each frame (prog :frames)
    (codegen vars [:res (frame :label) (frame :size)]))

  (each proc (prog :procs)
    (codegen-proc (if (proc :at) fixed-procs procs) proc))

  (when-let [at (prog :at)] (codegen main-body [:org at]))
  (codegen main-body [:label (prog :label)])
  (each stmt (prog :body) (codegen-stmt main-body stmt))

  (array/concat @[] equates main-body procs vars fixed-procs))

# ------------- ASSEMBLY GENERATION (backend) ------------- #

(def modes
  {:imp   (fn [mnemonic]       (string "    " mnemonic))
   :imm   (fn [mnemonic value] (string "    " mnemonic " #" value))
   :abs   (fn [mnemonic value] (string "    " mnemonic " " value))
   :abs-x (fn [mnemonic value] (string "    " mnemonic " " value ",x"))
   :abs-y (fn [mnemonic value] (string "    " mnemonic " " value ",y"))
   :ind-y (fn [mnemonic value] (string "    " mnemonic " (" value "),y"))})

(defn emit-item [code]
  (match code
    [:org addr]           (printf "* = $%04X" addr)
    [:label labl]         (print labl)
    [:equ labl value]     (printf "%s = $%X" labl value)
    [:res labl size]      (printf "%s .fill %d" labl size)
    [mnemonic :imp]       (print ((modes :imp) mnemonic))
    [mnemonic mode value] (print ((modes mode) mnemonic value))
    (errorf "Malformed code: `%q`" code)))

# ------------- WORKFLOW ------------- #

(defn main [& args]
  (when (< (length args) 2)
    (errorf "Usage: %s src-path" (args 0)))
  (def src (slurp (args 1)))

  (def program (parse-program (lex src)))
  # (pp program)
  # (def program ast)

  (def passed-around   # all info codegen could ever need
    (allocate-program  # compute frames and allocate labels
     (classify-conventions # assign calling conventions
      (annotate-program program)))) # typecheck, link declarations
  (def ir (codegen-program passed-around))  # emit a flat internal representation
  (each item ir (emit-item item)))  # emit 64tass 6502 assembly

# kept for debugging purposes
(def source `program addressing is
    buffer: 10 of byte;  -- buffer .fill 10
    i: byte;
    buffer_ptr: address;

    proc stuff (ptr: address; idx: byte) returns (thing: byte) is
    begin
        set thing = ptr[idx];
        return;
    end proc;
begin
    set buffer_ptr = &buffer;
    set i = 3;

    set buffer[i] = 69;

    call stuff (buffer_ptr, i) into (i);
end program;
`)
(def ast @{:kind :program
           :name "addressing"
           :globals @[@{:kind :array :name "buffer" :length 10 :type :byte}
                      @{:kind :var :name "i" :type :byte}
                      @{:kind :var :name "buffer_ptr" :type :address}]
           :procs @[@{:kind :proc
                      :name "stuff"
                      :args @[@{:kind :var :name "ptr" :type :address}
                              @{:kind :var :name "idx" :type :byte}]
                      :locals @[]
                      :returns @[@{:kind :var :name "thing" :type :byte}]
                      :body @[@{:kind :set
                                :lvalue @{:kind :ident :value "thing"}
                                :rvalue @{:kind :deref-ident
                                          :what @{:kind :ident :value "ptr"}
                                          :idx @{:kind :ident :value "idx"}}}
                              @{:kind :return}]}]
           :body @[@{:kind :set
                     :lvalue @{:kind :ident :value "buffer_ptr"}
                     :rvalue @{:kind :addrof
                               :what @{:kind :ident :value "buffer"}}}
                   @{:kind :set
                     :lvalue @{:kind :ident :value "i"}
                     :rvalue @{:kind :num :value 3}}
                   @{:kind :set
                     :lvalue @{:kind :deref-ident
                               :what @{:kind :ident :value "buffer"}
                               :idx @{:kind :ident :value "i"}}
                     :rvalue @{:kind :num :value 69}}
                   @{:kind :call
                     :target @{:kind :ident :value "stuff"}
                     :args @[@{:kind :ident :value "buffer_ptr"}
                             @{:kind :ident :value "i"}]
                     :into @[@{:kind :ident :value "i"}]}]})

# TODO: complete the `pure` convention: `call` statement
# TODO: inter-convention glue
# TODO: `pure+y` convention
# TODO: more flow control statements
# TODO: flow analysis and IR optimization
