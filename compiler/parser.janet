# ------------- LEXING ------------- #

(def- trivial-toks
  {":"   :colon         ";"   :semicolon   ","  :comma
   "="   :equals        "("   :left-paren  ")"  :right-paren
   "\\/" :bitwise-or    "/\\" :bitwise-and "["  :left-bracket
   "]"   :right-bracket "+"   :plus        "-"  :minus
   "(+)" :bitwise-xor   "&"   :addrof      "<>" :not-equals
   "<"   :less-than     ">"   :more-than   ".." :range})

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
   "loop"    :kw-loop    "some"      :kw-some
   "in"      :kw-in      "and"       :kw-and
   "or"      :kw-or      "decrement" :kw-decrement})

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
     :char (/ (* "'" (capture (any (if-not "'" 1))) "'")
              ,(fn [s] [:char s]))
     :string (/ (* "\"" (capture (any (if-not "\"" 1))) "\"")
              ,(fn [s] [:string s]))
     :token (/ (* ($) (+ :punct :word :hex :number :char :string)) ,(fn [p [k v]] [k v p]))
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
    (accept :kw-some)
    (let [_ (accept :kw-of)
          typ (expect-type)]
      @{:kind :array :implicit-length true :type typ})
    (accept :kw-extern)
    (let [typ (parse-type)]
      (put typ :extern true))
    (let [typ (expect-type)]
      @{:kind :var :type typ})))

(def- binary-ops 
  {:kw-or       {:bp 3  :op :cond-or} 
   :kw-and      {:bp 5  :op :cond-and}
   :bitwise-or  {:bp 10 :op :or}
   :bitwise-xor {:bp 15 :op :xor}
   :bitwise-and {:bp 20 :op :and}
   :less-than   {:bp 30 :op :lt}
   :less-equals {:bp 30 :op :lte}
   :more-than   {:bp 30 :op :gt}
   :more-equals {:bp 30 :op :gte}
   :equals      {:bp 30 :op :equ}
   :not-equals  {:bp 30 :op :nequ}
   :plus        {:bp 40 :op :add}
   :minus       {:bp 40 :op :sub}})
(def- in-bp 30) # same as comparison

(defn- parse-ident []
  @{:kind :ident :value (expect-name)})

(var- parse-deref-or-ident nil)
(var- parse-expr-array nil)

(defn parse-expr [&opt min-bp]
  (default min-bp 0)
  (var lhs
       (case (kind)
         :num        (let [t (next!)] @{:kind :num :value (t 1)})
         :char       (let [t (next!)] @{:kind :num :value (get (t 1) 0)}) # TODO: escaping

         :ident      (parse-deref-or-ident)
         :left-paren (do (next!)
                         (def e (parse-expr 0))
                         (expect :right-paren)
                         e)
         :addrof (do (next!)
                     (def what (parse-deref-or-ident))
                     @{:kind :addrof :what what})
         :left-bracket (parse-expr-array)
         :string (let [t (next!) # TODO: escaping
                       items @[]]
                   (each c (t 1)
                     (array/push items @{:kind :num :value c}))
                   @{:kind :array :inits items})

         (fail "expression")))
  (forever
    (def info (binary-ops (kind)))
    (cond
      (and (at? :kw-in) (<= min-bp in-bp))
      (do
        (next!)
        (def lo (parse-expr (+ in-bp 1)))
        (expect :range)
        (def hi (parse-expr (+ in-bp 1)))
        (set lhs @{:kind :in :what lhs :lo lo :hi hi}))

      (and info (>= (info :bp) min-bp))
      (do
        (next!)
        (def rhs (parse-expr (+ (info :bp) 1)))
        (set lhs @{:kind :binop :op (info :op) :lhs lhs :rhs rhs}))

      (break)))
  lhs)

(set parse-expr-array
     (fn []
       (expect :left-bracket)
       (def inits @[])
       (while (not (at? :right-bracket))
         (def init (parse-expr))
         (unless (at? :right-bracket) (expect :comma))
         (array/push inits init))
       (expect :right-bracket)
       @{:kind :array :inits inits}))

(defn- parse-typed-name []
  (def name (expect-name))
  (expect :colon)
  (def typ (parse-type))
  (put typ :name name))

(defn- parse-var-decl []
  (def v (parse-typed-name))
  (when (accept :kw-at) (put v :at (expect-num)))
  (when (accept :equals)
    (def init (parse-expr))
    (put v :init init))
  (expect :semicolon)
  v)

(defn- parse-var-decls []            # for proc locals
  (def out @[])
  (while (not (at? :kw-begin))
    (array/push out (parse-var-decl)))
  out)

(set parse-deref-or-ident
     (fn []
       (def id (parse-ident))
       (if (at? :left-bracket)
         (do (next!)
             (def idx (parse-expr 0))
             (expect :right-bracket)
             @{:kind :deref-ident :what id :idx idx})
         id)))

(defn- parse-stmt-set []
  (accept :kw-set)
  (def lvalue (parse-deref-or-ident))
  (expect :equals)
  (def rvalue (parse-expr))
  (expect :semicolon)
  @{:kind :set :lvalue lvalue :rvalue rvalue})

(defn- parse-stmt-call []
  (expect :kw-call)
  (def target (parse-ident))
  (def args (if (at? :left-paren) (parse-list parse-expr :comma) @[]))
  (def into (if (accept :kw-into)
              (if (at? :left-paren)
                (parse-list parse-ident :comma)
                @[(parse-ident)])
              @[]))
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
  (expect :semicolon)
  @{:kind :increment :what what})

(defn parse-stmt-decrement []
  (expect :kw-decrement)
  (def what (parse-expr))
  (expect :semicolon)
  @{:kind :decrement :what what})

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
                                   :kw-decrement (parse-stmt-decrement)
                                   :kw-loop (parse-stmt-loop)
                                   (cond
                                     (and (at? :ident) (not (keywords ((peek) 1))))
                                     (parse-stmt-set)
                                     (fail "statement")))))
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
