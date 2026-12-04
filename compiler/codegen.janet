# ------------- CODEGEN ------------- #

# [:org at] -> * = at
# [:label lbl] -> lbl
# [:equ label at] -> label = at
# [:res label size] -> label .fill size
# [:data label items] -> label .type data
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

(defn codegen-and [out operands]
  (codegen out [:and ;operands]))

(def binops
  {:add {:gen codegen-add :commutative true}
   :sub {:gen codegen-sub :commutative false}
   :and {:gen codegen-and :commutative true}})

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
         :num (codegen out [:lda ;(operand expr)])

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

(defn- emit-cmp-jump [out op sense labl]
  (defn j [mnemonic target] (codegen out [mnemonic :abs target]))
  (case (if (or (= op :le) (= op :gt)) :le-gt op)
    :equ (j (if sense :beq :bne) labl)
    :neq (j (if sense :bne :beq) labl)
    :lt  (j (if sense :bcc :bcs) labl)
    :ge  (j (if sense :bcs :bcc) labl)
    :le-gt
    (if (= sense (= op :le))
      (do (j :bcc labl) (j :beq labl))
      (let [skip (fresh-label "skip")]
        (j :beq skip) (j :bcs labl)
        (codegen out [:label skip])))
    (errorf "Unknown comparison `%V`" op)))

(defn emit-comparison [out expr sense labl]
  (case (expr :kind)
    :binop
    (do
      (emit-expr-value out (expr :lhs))
      (codegen out [:cmp ;(operand (expr :rhs))])
      (emit-cmp-jump out (expr :op) sense labl))
    :in
    (if sense # FIXME: ugly ass code
      (let [skip (fresh-label "not_in")]
        (emit-expr-value out (expr :what))
        (codegen out [:cmp ;(operand (expr :lo))])
        (emit-cmp-jump out :lt true skip)
        (codegen out [:cmp ;(operand (expr :hi))])
        (emit-cmp-jump out :le true labl)
        (codegen out [:label skip]))
      (do
        (emit-expr-value out (expr :what))
        (codegen out [:cmp ;(operand (expr :lo))])
        (emit-cmp-jump out :lt true labl)
        (codegen out [:cmp ;(operand (expr :hi))])
        (emit-cmp-jump out :gt true labl)))
    (errorf "Unknown comparison expression `%V`" (expr :kind))))

(defn emit-jump-if [out expr sense labl]
  (case (expr :op)
    :cond-and (if sense
                (let [skip (fresh-label "skip")]
                  (emit-jump-if out (expr :lhs) false skip)
                  (emit-jump-if out (expr :rhs) true labl)
                  (codegen out [:label skip]))
                (do (emit-jump-if out (expr :lhs) false labl)
                    (emit-jump-if out (expr :rhs) false labl)))
    :cond-or (if sense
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
    :loop   (codegen-stmt-loop out stmt)
    :break  (codegen-stmt-break out stmt)
    :next   (codegen-stmt-next out stmt)
    # :increment   (codegen-stmt-increment out stmt)
    # :decrement   (codegen-stmt-decrement out stmt)
    (errorf "Cannot generate statement `%V`" (stmt :kind))))

(set codegen-block
     (fn [out body]
       (each stmt body
         (codegen-stmt out stmt))))

(defn- proc-all-vars [proc]
  (def res (array/concat @[] (proc :args) (proc :returns)))
  (if (proc :locals)
    (array/concat res (proc :locals))
    res))

(defn- codegen-proc [out proc]
  (unless (proc :extern)
    (when-let [at (proc :at)] (codegen out [:org at]))
    (codegen-label out proc)
    (each stmt (proc :body) (codegen-stmt out stmt))))

(defn- init-directive [init]
  (case (init :kind)
    :num    (init :value)
    :addrof (label-of (init :what))
    (errorf "Internal: unchecked initializer `%q`" init)))

(defn- data-directive [decl]
  (def init (decl :init))
  (if (= (decl :kind) :array)
    (map init-directive (init :inits))
    [(init-directive init)]))

(defn program [prog]
  (def equates     @[]) # constants: label = value
  (def main-body   @[])
  (def procs       @[])
  (def vars        @[]) # variables: label .fill size
  (def data        @[]) # variables with initial value
  (def fixed-procs @[]) # `proc` with `at`

  (codegen equates [:equ (tragolptr0 :name) (tragolptr0 :address)])

  (each decl (prog :globals)
    (unless (decl :extern)
      (cond
        (decl :at)
        (codegen equates [:equ (decl :label) (decl :at)])

        (decl :init)
        (codegen data [:data (decl :label) (decl :type) (data-directive decl)])

        (codegen vars [:res (decl :label) (decl :size)]))
      ))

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

  (array/concat @[] equates main-body procs vars data fixed-procs))
