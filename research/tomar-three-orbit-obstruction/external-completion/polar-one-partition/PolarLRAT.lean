import Std.Tactic.BVDecide.LRAT
import Lean.Elab.Tactic.ElabTerm
open Std.Sat
open Std.Tactic.BVDecide

private def splitWords (s : String) : List String :=
  (s.splitOn " ").filter (! ·.isEmpty)

def readCNF (s : String) : Option (CNF Nat) := do
  let parts := (s.splitOn "\n").filter (! ·.isEmpty)
  let head :: remain := parts | none
  let ["p","cnf",n,m] := splitWords head | none
  let n ← n.toNat?
  let m ← m.toNat?
  if remain.length ≠ m then none else
  (remain.foldlM (init := (#[] : Array (CNF.Clause Nat)))
    (fun (acc : Array (CNF.Clause Nat)) (ln : String) => do
    let vals : List Int ← (splitWords ln).mapM String.toInt?
    if vals.getLast? ≠ some 0 then none else
    let row : CNF.Clause Nat ← vals.dropLast.mapM (fun (k : Int) =>
      if k = 0 || k.natAbs > n then none else some (k.natAbs - 1, k > 0))
    pure (acc.push row))).map Array.toList

def trimmedCNF : CNF Nat :=
  (readCNF (include_str "small.cnf")).getD []

def proofActions : Array LRAT.IntAction :=
  ((LRAT.parseLRATProof (include_str "small.lrat").toUTF8).toOption).getD #[]

set_option maxHeartbeats 0 in
theorem certificate_accepted : LRAT.check proofActions trimmedCNF = true := by native_decide

theorem polar_shore_trimmed_unsat : trimmedCNF.Unsat :=
  LRAT.check_sound proofActions trimmedCNF certificate_accepted

#print axioms polar_shore_trimmed_unsat
