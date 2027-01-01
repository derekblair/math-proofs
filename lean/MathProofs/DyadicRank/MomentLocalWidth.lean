import MathProofs.DyadicRank.MomentLocalSize
import MathProofs.DyadicRank.MomentTraceProgram

/-! The local estimate never exceeds the previous uniform estimate.
Only the distinct nonblank rows contribute to the actual alphabet. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Finset
open MomentTrace (Width onCuts degree extra rows)
variable {V : Type} [DecidableEq V] {N : V → List V} {vs : List V} {d q : ℕ}

theorem letters_le (h : Width N q (d+1) vs) : letters N vs ≤ q+q+1 := by
  rw [Width,onCuts] at h
  exact (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_union_le _ _).trans (Nat.add_le_add h.1 h.2.1)))

theorem degree_pred (a : ℕ) : degree (a-1) + extra (a-1) = degree a := by
  cases a with
  | zero => decide
  | succ a => exact (MomentTrace.degree_succ a).symm

theorem mass_width (h : Width N q d vs) (a : ℕ) :
    mass N d vs a ≤ 2^d * (q+q+1)^degree a := by
  induction d generalizing vs a with
  | zero =>
    rw [mass]
    change 0 < _
    positivity
  | succ d ih =>
    have hb := letters_le h
    rw [Width,onCuts] at h
    have hs (j : ℕ) : mass N d (left vs) j + mass N d (right vs) j ≤
        2^(d+1)*(q+q+1)^degree j :=
      (Nat.add_le_add (ih (a := j) h.2.2.1) (ih (a := j) h.2.2.2)).trans_eq (by rw [pow_succ 2 d]; ring)
    rw [mass]
    refine max_le (hs a) ((Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (hs (a-1))).trans_eq ?_)
    rw [← degree_pred a,pow_add (q+q+1)]
    ring

theorem budget_width (h : Width N q d vs) (k a : ℕ) :
    budget N k d vs a ≤ MomentTrace.cap k q d a := by
  refine (Nat.mul_le_mul_right _ (mass_width h a)).trans_eq ?_
  unfold growth MomentTrace.cap
  ring

end DyadicRank.MomentLocal
