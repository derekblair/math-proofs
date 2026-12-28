import MathProofs.DyadicRank.StoredQuotGuard
import MathProofs.DyadicRank.StoredQuotProgram

/-! Only the admitting branch forms the quotient program. The
two restricted panels cost no more than two full mask passes. -/
namespace DyadicRank.StoredQuot
open Batch (bits)
open Route (Input)
open MomentTwin (Maps)
open Sieve.Pinned.Discovery (ids)
variable {n : ℕ}

def attempt (N : Input n) (p U : ℕ) : Option (StoredJet.Program n p) :=
  let C := labels N
  if (over N C U).1 then none else some (StoredBind.program (sums C p) (main N C p))

theorem attempt_eq (N : Input n) (p U : ℕ) :
    attempt N p U = if count N (labels N) ≤ U then some (generate N p) else none := by
  dsimp only [attempt]
  rw [(over_spec N (labels N) U).1]
  by_cases h : count N (labels N) ≤ U
  · simp only [decide_eq_false (not_lt.mpr h),Bool.false_eq_true,ite_false,ite_eq_left h]
    <;> rfl
  · simp only [decide_eq_true (lt_of_not_ge h),ite_true,ite_eq_right h]

def panelPrice (n e : ℕ) := (n+e)*Route.step n+n*(Route.height n+2)

theorem restrict_bound (N : Input n) (f : Fin n → Fin n) {e : ℕ} (he : Arena.entries N ≤ e) :
    (restrict N f).2 ≤ panelPrice n e := by
  have hh := Route.panel_cost N (List.finRange n) (reps f) (List.nodup_finRange n)
  rw [Route.volume,ids,List.length_finRange] at hh
  have hl : (reps f).length ≤ n := (List.length_filter_le _ _).trans_eq (List.length_finRange n)
  exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add hl he)) _)

noncomputable def checkFee (N : Input n) (C : Maps n) (U : ℕ) :=
  (MomentTwin.discover N).2 + (MomentTwin.transpose N).2 +
    (restrict (turn N) C.left).2 + (restrict N C.right).2 + (over N C U).2 +
    (n+1)*(8*(Route.height n+1)+8)

noncomputable def checkPrice (n e U : ℕ) :=
  let h := bits n
  let w := width n U
  MomentTwin.findPrice n e h + MomentTwin.transposePrice n e h +
    panelPrice n e + panelPrice n e + (columns w n e e+w) +
    (n+1)*(8*(Route.height n+1)+8)

theorem check_bound (N : Input n) (U : ℕ) :
    checkFee N (labels N) U ≤ checkPrice n (Arena.entries N) U := by
  have hl : Arena.entries (turn N) ≤ Arena.entries N := MomentTwin.transpose_length N
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (MomentTwin.discover_spec N le_rfl).2 (MomentTwin.transpose_bound N))
    (restrict_bound _ _ hl)) (restrict_bound N _ le_rfl)) (over_spec N (labels N) U).2) _

end DyadicRank.StoredQuot
