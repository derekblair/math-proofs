import Std.Tactic.BVDecide.LRAT

open Std.Sat
open Std.Tactic.BVDecide.LRAT

private def lineTokens (s : String) : List String :=
  ((s.trimAscii.toString).splitOn " ").filter (· != "")

private def getFormula (filename : System.FilePath) : IO (CNF Nat) := do
  let h ← IO.FS.Handle.mk filename .read
  let header ← h.getLine
  let [p, cnf, ns, ls] := lineTokens header
    | throw (IO.userError "Malformed CNF header")
  let some n := ns.toNat? | throw (IO.userError "Bad variable count")
  let some l := ls.toNat? | throw (IO.userError "Bad clause count")
  if p != "p" || cnf != "cnf" then throw (IO.userError "Expected DIMACS CNF")
  let mut F : CNF Nat := []
  for _ in [:l] do
    let s ← h.getLine
    let mut C : CNF.Clause Nat := []
    let mut ended := false
    for w in lineTokens s do
      let some x := w.toInt? | throw (IO.userError "Noninteger DIMACS literal")
      if ended then throw (IO.userError "Unexpected token after DIMACS clause")
      if x == 0 then ended := true
      else
        if x.natAbs > n then throw (IO.userError "Out-of-range DIMACS literal")
        C := (x.natAbs - 1, x > 0) :: C
    if !ended then throw (IO.userError "Missing terminal zero in DIMACS clause")
    F := C.reverse :: F
  if !(← h.getLine).trimAscii.isEmpty then throw (IO.userError "Trailing DIMACS bytes")
  return F.reverse

def main (args : List String) : IO Unit := do
  let [cnfFilename, proofFilename] := args | throw (IO.userError "expected CNF and LRAT paths")
  let formula ← getFormula cnfFilename
  let proof ← loadLRATProof proofFilename
  IO.println s!"Lean library check: {formula.length} clauses, {proof.size} actions"
  if check proof formula then
    IO.println "Std.Tactic.BVDecide.LRAT.check accepted; soundness theorem Std.Tactic.BVDecide.LRAT.check_sound applies."
  else throw (IO.userError "Lean LRAT check rejected")

#print axioms Std.Tactic.BVDecide.LRAT.check_sound
