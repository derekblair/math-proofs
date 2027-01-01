import MathProofs.DyadicRank.MomentChoiceRates

/-! The branch depends on the measured counts alone, including
the tie at zero. Neither price nor rank is a program input. -/
noncomputable section
namespace DyadicRank.MomentChoice
open Batch (bits)
open MomentWire (Cells need port)
open MomentReuse (Answer)
open MomentLocal (root)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p z : ℕ}

def jobs (o : Order (Fin n)) (N : Input n) (p : ℕ) := min (walks N) (root o N p)

def work (o : Order (Fin n)) (N : Input n) (M p : ℕ) :=
  if (survey o N p).1 then 0 else need o N M p

def request (o : Order (Fin n)) (N : Input n) (M p : ℕ) :=
  max (work o N M p) (port n M p)

def branch (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) : Reply n M p :=
  if (survey o N p).1 then walk N M w s else MomentReuse.run o N M w s

theorem branch_iff (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    (branch o N M w s).1 ≠ none ↔ request o N M p ≤ s.length := by
  rw [branch,request,work]
  split
  · rw [max_eq_right (Nat.zero_le _),walk_iff]
  · exact MomentReuse.run_iff _ _ _ _ _

def solver (h u p : ℕ) := max (walkRate h u p) (keyRate h u p)

set_option maxHeartbeats 1200000 in
theorem branch_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) (he : Arena.entries N ≤ z) (hz : n+1+jobs o N p ≤ z) :
    let y := branch o N M w s
    (request o N M p ≤ s.length → Answer N M w s (work o N M p) y.1) ∧
      y.2 ≤ z*solver (bits n) (bits M) p := by
  by_cases h : (survey o N p).1 = true
  · have ht := (choose_iff o N p).mp h
    rw [jobs,min_eq_left ht] at hz
    obtain ⟨ha,hc⟩ := walk_spec o N hn M w hm hw s
    simp only [branch,request,work,ite_eq_left h,max_eq_right (Nat.zero_le (port n M p))]
    exact ⟨ha,(hc.trans (walk_bound N M hp (by omega) he (by omega))).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _))⟩
  · have ht := le_of_not_ge (mt (choose_iff o N p).mpr h)
    rw [jobs,min_eq_right ht] at hz
    obtain ⟨ha,hc⟩ := key_spec o N hn M w hm hw (perRow_size o N p) s
    simp only [branch,request,work,ite_eq_right h]
    exact ⟨ha,(hc.trans (key_bound_price o N M ht he hz)).trans
      (Nat.mul_le_mul_left _ (le_max_right _ _))⟩

end DyadicRank.MomentChoice
