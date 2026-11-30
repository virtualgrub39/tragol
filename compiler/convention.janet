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

(defn classify [prog]
  (each proc (prog :procs) (classify-proc proc))
  prog)
