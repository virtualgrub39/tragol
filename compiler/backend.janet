# ------------- ASSEMBLY GENERATION (backend) ------------- #

(def- modes
  {:imp   (fn [mnemonic]       (string "    " mnemonic))
   :imm   (fn [mnemonic value] (string "    " mnemonic " #" value))
   :abs   (fn [mnemonic value] (string "    " mnemonic " " value))
   :abs-x (fn [mnemonic value] (string "    " mnemonic " " value ",x"))
   :abs-y (fn [mnemonic value] (string "    " mnemonic " " value ",y"))
   :ind-y (fn [mnemonic value] (string "    " mnemonic " (" value "),y"))})

(defn- format-item [item]
  (cond
    (number? item) (string/format "$%X" item)
    (string? item) item
    (errorf "Malformed data item `%q`" item)))

(defn- emit-data [labl elem-type items]
  (def directive
    (case elem-type
      :byte ".byte"
      :address ".word"
      (errorf "Unknown data element type `%V`" elem-type)))
  (print labl)
  (loop [start :range [0 (length items) 8]]
    (def row (slice items start (min (length items) (+ start 8))))
    (printf "    %s %s" directive (string/join (map format-item row) ", "))))

(defn emit-directive [code]
  (match code
    [:org addr]           (printf "* = $%04X" addr)
    [:label labl]         (print labl)
    [:equ labl value]     (printf "%s = $%X" labl value)
    [:res labl size]      (printf "%s .fill %d" labl size)
    [:data labl typ items](emit-data labl typ items)
    [mnemonic :imp]       (print ((modes :imp) mnemonic))
    [mnemonic mode value] (print ((modes mode) mnemonic value))
    (errorf "Malformed code: `%q`" code)))
