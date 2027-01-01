import MathProofs.DyadicRank.StoredCoverValue
import MathProofs.DyadicRank.StoredCoverSize
import MathProofs.DyadicRank.StoredQuotRun

/-! The cap must already cover n+1 and the original input
length. Only the expansion tests depend on the support structure. -/
namespace DyadicRank.StoredCover
open Route (Input)
open StoredJet (Program)
open StoredQuot (labels count over over_spec)
variable {n U p : ℕ} {N : Input n}

def load (N : Input n) := min (count N (labels N)) (visits N)

def capacity (N : Input n) := max (max (n+1) (Arena.entries N)) (load N)

def select (N : Input n) (p U : ℕ) : Option (Program n p) :=
  match StoredQuot.attempt N p U with
  | some P => some P
  | none =>
    let B := loops N
    let C := labels B
    if (over B C U).1 then none else some (build B C p)

theorem select_eq (N : Input n) (p U : ℕ) :
    select N p U = if count N (labels N) ≤ U then some (StoredQuot.generate N p)
      else if visits N ≤ U then some (generate N p) else none := by
  rw [select,StoredQuot.attempt_eq]
  by_cases h : count N (labels N) ≤ U
  · rw [ite_eq_left h,ite_eq_left h]
  · simp only [ite_eq_right h,(over_spec (loops N) (labels (loops N)) U).1,
      decide_eq_true_eq,visits,generate]
    split
    next hu => erw [ite_eq_right (not_le.mpr hu)]
    next hu => erw [ite_eq_left (le_of_not_gt hu)]

theorem miss (h : U < load N) (p : ℕ) : select N p U = none := by
  obtain ⟨ha,hb⟩ := lt_min_iff.mp h
  rw [select_eq,ite_eq_right (not_le.mpr ha),ite_eq_right (not_le.mpr hb)]

def rate (p : ℕ) := max (StoredQuot.rate p) (8+2*factor p)

theorem fits (N : Input n) (p : ℕ) (hn : n+1 ≤ U) (hv : visits N ≤ U) :
    (generate N p).code.length ≤ U*rate p := by
  have h : 8*n+3 ≤ U*8 := by omega
  refine (generate_spec N p).2.2.trans ?_
  refine (Nat.add_le_add h (Nat.mul_le_mul_right (factor p) (Nat.mul_le_mul_left 2 hv))).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left U (le_max_right (StoredQuot.rate p) (8+2*factor p)))
  exact le_of_eq (by ring)

end DyadicRank.StoredCover
