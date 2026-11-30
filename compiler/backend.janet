# ------------- ASSEMBLY GENERATION (backend) ------------- #

(def- modes
  {:imp   (fn [mnemonic]       (string "    " mnemonic))
   :imm   (fn [mnemonic value] (string "    " mnemonic " #" value))
   :abs   (fn [mnemonic value] (string "    " mnemonic " " value))
   :abs-x (fn [mnemonic value] (string "    " mnemonic " " value ",x"))
   :abs-y (fn [mnemonic value] (string "    " mnemonic " " value ",y"))
   :ind-y (fn [mnemonic value] (string "    " mnemonic " (" value "),y"))})

(defn emit-directive [code]
  (match code
    [:org addr]           (printf "* = $%04X" addr)
    [:label labl]         (print labl)
    [:equ labl value]     (printf "%s = $%X" labl value)
    [:res labl size]      (printf "%s .fill %d" labl size)
    [mnemonic :imp]       (print ((modes :imp) mnemonic))
    [mnemonic mode value] (print ((modes mode) mnemonic value))
    (errorf "Malformed code: `%q`" code)))
