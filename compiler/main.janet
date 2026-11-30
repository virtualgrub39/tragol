(import ./parser :as parser)
(import ./annotate :as annotate)
(import ./convention :as convention)
(import ./allocate :as allocate)
(import ./codegen :as codegen)
(import ./backend :as backend)

(defn main [& args]
  (when (< (length args) 2)
    (errorf "Usage: %s src-path" (args 0)))
  (def src (slurp (args 1)))

  (def program (parser/parse-program (parser/lex src)))
  # (pp program)
  # (def program ast)

  (def passed-around   # all info codegen could ever need
    (allocate/program  # compute frames and allocate labels
     (convention/classify # assign calling conventions
      (annotate/program program)))) # typecheck, link declarations
  (def ir (codegen/program passed-around))  # emit a flat internal representation
  (each item ir (backend/emit-directive item)) # emit 64tass 6502 assembly
  0)  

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
# TODO: char literals, string literals and array literals
# TODO: add location info to AST nodes

