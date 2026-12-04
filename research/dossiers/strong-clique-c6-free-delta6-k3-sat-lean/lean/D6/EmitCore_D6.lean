module

public import D6.CNFCore_D6

/-!
# D6.EmitCore_D6

Pure-`Init` streaming DIMACS CNF serializer (`#eval` helper imported by
`EmitC6_D6_s<k>.lean`). Calls `cnfD6Gen 6 21` and `leafIdD6` directly so
emitted DIMACS matches `cnfD6` / `cnfD6NumVars` definitionally.
-/

namespace D6

@[expose] public section

def clauseToLine (c : Clause) : String :=
  String.intercalate " " (c.map toString) ++ " 0"

def writeDIMACSStream (path : String) (numVars : Nat) (clauses : CNF) : IO Unit :=
  IO.FS.withFile ⟨path⟩ .write fun h => do
    let mut acc := s!"p cnf {numVars} {clauses.length}\n"
    let mut cnt := 0
    for c in clauses do
      acc := acc ++ clauseToLine c ++ "\n"
      cnt := cnt + 1
      if cnt ≥ 256 then
        h.putStr acc
        acc := ""
        cnt := 0
    if !acc.isEmpty then
      h.putStr acc

def emitLeafD6 (outDir : String) (leaf : LeafD6) : IO Unit := do
  let g := cnfD6Gen 6 21 leaf
  let nv := g.2
  let cls := g.1
  let fname := s!"{outDir}/{leafIdD6 leaf}.cnf"
  writeDIMACSStream fname nv cls

def emitShardD6 (leaves : List LeafD6) : IO Unit := do
  let outDir := (← IO.getEnv "D6_EMIT_DIR").getD "/tmp/D6SAT/cnf_lean"
  IO.FS.createDirAll ⟨outDir⟩
  for leaf in leaves do
    emitLeafD6 outDir leaf
  IO.println s!"Emitted {leaves.length} D6 CNFs into {outDir}"

end

end D6
