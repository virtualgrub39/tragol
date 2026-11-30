(declare-project
  :name "tragol"
  :description "high level language tailor-made for 6502")

(declare-executable
  :name "tragolc"
  :entry "main.janet"
  :deps ["parser.janet"
         "annotate.janet"
         "allocate.janet"
         "backend.janet"
         "codegen.janet"
         "convention.janet"
         "type-info.janet"])
