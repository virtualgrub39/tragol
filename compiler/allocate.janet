(import ./type-info :as types)

# ------------- CALL GRAPH ------------- #

(def- main-node "<main>")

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

(defn- proc-all-vars [proc]
  (def res (array/concat @[] (proc :args) (proc :returns)))
  (if (proc :locals)
    (array/concat res (proc :locals))
    res))

(defn- proc-frame-size [proc]
  (var n 0)
  (each decl (proc-all-vars proc)
    (unless (decl :at)
      (+= n ((types/info (decl :type)) :size))))
  n)

(defn- decl-size [decl]
  (case (decl :kind)
    :array (* (decl :length) ((types/info (decl :type)) :size))
    ((types/info (decl :type)) :size)))

(defn- assign-proc-labels [proc depth]
  (var off 0)
  (each decl (proc-all-vars proc)
    (put decl :size (decl-size decl))
    (if (decl :at)
      (put decl :label (string (proc :name) "_" (decl :name)))
      (do
        (put decl :label (string "frame_" depth "+" off))
        (+= off (decl :size))))))

(defn- shared-frames [prog]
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

(defn- assign-raw-labels [prog]
  (def raw-procs (filter |(= :raw ($ :convention)) (prog :procs)))
  (each proc raw-procs
    (each decl (proc-all-vars proc)
      (put decl :size (decl-size decl))
      (put decl :label (string (proc :name) "_" (decl :name))))))

(defn program [prog]
  (put prog :label (prog :name))

  (each proc (prog :procs)
    (put proc :label (proc :name)))

  (each decl (prog :globals)
    (put decl :label (decl :name))
    (put decl :size (decl-size decl)))

  (put prog :frames (shared-frames prog))
  (assign-raw-labels prog)
  prog)
