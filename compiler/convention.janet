# ------------- CALLING CONVENTION ALLOCATION ------------- #

(def- commutative-alu-ops @{:add true :and true :or true :xor true})
(def- alu-ops (merge commutative-alu-ops @{:sub true}))

(defn- reject [] (error :wont-fit))

(defn- join [states]
  (def live (filter |(not= $ :dead) states))
  (cond
    (empty? live) :dead
    (all |(= $ (first live)) live) (first live)
    (reject)))

(defn- check-return [a ret]
  (unless (or (nil? ret) (= a ret)) (reject)))

(defn- direct-operand? [expr ctx] # in memory or an immediate
  (case (expr :kind)
    :num true
    :ident (not (get (ctx :own) (expr :value))) # own args are NOT in memory
    false))

(defn- eval-in-A? [expr a-var ctx]
  (case (expr :kind)
    :num   true
    :ident (= (expr :value) a-var)
    :binop (let [op (expr :op)
                 l  (expr :lhs)
                 r  (expr :rhs)]
             (and (get alu-ops op)
                  (or (and (direct-operand? r ctx) (eval-in-A? l a-var ctx))
                      (and (get commutative-alu-ops op)
                           (direct-operand? l ctx)
                           (eval-in-A? r a-var ctx)))))
    false))

(defn- a-side? [expr a]
  (when (and (= (expr :kind) :ident) (= (expr :value) a))
    (put expr :in :A)
    true))

(defn- check-cond-in-a [expr a ctx]
  (case (expr :kind)
    :in
    (unless (and (a-side? (expr :what) a)
                 (direct-operand? (expr :lo) ctx)
                 (direct-operand? (expr :hi) ctx))
      (reject))

    :binop
    (if (or (= (expr :op) :and) (= (expr :op) :or))
      (do (check-cond-in-a (expr :lhs) a ctx)
          (check-cond-in-a (expr :rhs) a ctx))
      (unless (or (and (a-side? (expr :lhs) a) (direct-operand? (expr :rhs) ctx))
                  (and (a-side? (expr :rhs) a) (direct-operand? (expr :lhs) ctx)))
        (reject)))

    (reject)))

(defn- uses-var? [expr v]
  (case (expr :kind)
    :ident (= (expr :value) v)
    :binop (or (uses-var? (expr :lhs) v) (uses-var? (expr :rhs) v))
    false))

(defn- mark-a-var [expr a-var]
  (when a-var
    (case (expr :kind)
      :ident (when (= (expr :value) a-var)
               (put expr :in :A))
      :binop (do (mark-a-var (expr :lhs) a-var)
                 (mark-a-var (expr :rhs) a-var))
      nil)))

(defn- pure-walk-set [stmt a ctx]
  (def lv (stmt :lvalue))
  (def rhs (stmt :rvalue))
  (def name (lv :value))

  (unless (and (= (lv :kind) :ident) (get (ctx :own) name))
    (reject))
  (when (and (not= a :none) (not= a name) (not (uses-var? rhs a)))
    (reject))
  (unless (eval-in-A? rhs a ctx) (reject))
  (mark-a-var rhs a)
  (put rhs :in :A)
  (put lv :in :A)
  name)

(defn- pure-walk-call [stmt a ctx]
  (def args (stmt :args))
  (def into (stmt :into))
  (when (or (> (length args) 1) (> (length into) 1)) (reject))
  (each arg args
    (unless (or (eval-in-A? arg a ctx) (direct-operand? arg ctx)) (reject))
    (mark-a-var arg a))
  (cond
    (empty? into) :none
    (let [dst (first into)]
      (unless (= (dst :kind) :ident) (reject))
      (if (get (ctx :own) (dst :value))
        (do (put dst :in :A) (dst :value))
        :none))))

(var- pure-walk-block nil)

(defn- pure-walk-stmt [stmt a ctx]
  (case (stmt :kind)
    :set (pure-walk-set stmt a ctx)

    :call (pure-walk-call stmt a ctx)

    :return (do (check-return a (ctx :ret)) :dead)

    :break (do (array/push
                (or (ctx :breaks)
                    (errorf "`break` outside of a loop"))
                a) :dead)
    :next (do (unless (= a (ctx :head)) (reject)) :dead)

    :if
    (do
      (each clause (stmt :clauses)
        (check-cond-in-a (clause :cond) a ctx))
      (join [;(map |(pure-walk-block ($ :body) a ctx) (stmt :clauses))
             (pure-walk-block (stmt :else) a ctx)]))
    :while
    (let [inner (merge ctx {:head a :breaks @[]})]
      (check-cond-in-a (stmt :cond) a ctx)
      (def end (pure-walk-block (stmt :body) a inner))
      (unless (or (= end :dead) (= end a)) (reject))
      (join [a ;(inner :breaks)]))

    :loop
    (let [inner (merge ctx {:head a :breaks @[]})
          end   (pure-walk-block (stmt :body) a inner)]
      (unless (or (= end :dead) (= end a)) (reject))
      (join (inner :breaks)))
    
    (errorf "Pure classifier: unhandled statement %V" (stmt :kind))))

(set pure-walk-block 
     (fn [stmts a ctx]
       (var state a)
       (each stmt stmts
         (unless (= state :dead)
           (set state (pure-walk-stmt stmt state ctx))))
       state))

(defn- try-convention-pure [proc]
  "Convention: <= 1 argument, <= 1 return argument (both of type `byte`), no locals, no temporary variables"
  (def args    (proc :args))
  (def returns (proc :returns))
  (when (> (length args)    1) (break nil))
  (when (> (length returns) 1) (break nil))
  (when (not (empty? (proc :locals))) (break nil))

  (when (and (= 1 (length args)) (not= :byte ((args 0) :type))) (break nil))
  (when (and (= 1 (length returns)) (not= :byte ((returns 0) :type))) (break nil))

  (def ret-name (if (= 1 (length returns)) ((returns 0) :name)))
  (def arg-name (if (= 1 (length args))    ((args 0) :name)))

  (def own @{})
  (when arg-name (put own arg-name true))
  (when ret-name (put own ret-name true))
  
  (def [ok? result]
    (protect
      (do
        (def end (pure-walk-block (proc :body) (or arg-name :none)
                                  @{:own own :ret ret-name}))
        (unless (= end :dead) (check-return end ret-name))
        true)))
  (cond
    ok?                    true
    (= result :wont-fit)   false
    (error result)))

(defn- classify-proc [proc]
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

(defn classify [prog]
  (each proc (prog :procs) (classify-proc proc))
  prog)
