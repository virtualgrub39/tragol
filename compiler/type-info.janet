(def info
  {:byte    {:fits? (fn [v] (<= v 255))
             :size 1}
   :address {:fits? (fn [v] (<= v 65535))
             :size 2}})
