import MathProofs.DyadicRank.StoredChainGapRank

/-! With loops, equal rows or columns could only hide a reverse
arc. The intervening vertex distinguishes its two endpoints. -/
noncomputable section
namespace DyadicRank.StoredChain.Gap
open Finset
open Route (Input)
open Sieve.Pinned (sources walks)
open StoredQuot (labels labels_eq reps reps_spec count count_eq)
open StoredCover (loops)
variable {n : ℕ} {B : Input n} {D : Prop}

def Rule (B : Input n) (D : Prop) : Prop :=
  ∀ x y, y ∈ B x ↔ x < y ∨ x.val = 2 ∧ y.val = 0 ∨ x = y ∧ D

theorem strict_rule (n : ℕ) : Rule (hostList n) False := by
  intro x y
  simp [arc]

theorem closed_rule (n : ℕ) : Rule (loops (hostList n)) True := by
  intro x y
  simp only [loops,List.mem_cons,arc,eq_comm (a := y) (b := x),and_true]
  tauto

theorem Rule.row_le (h : Rule B D) {x y : Fin n}
    (he : (B x).toFinset = (B y).toFinset) : x ≤ y := by
  have hi (a : Fin n) : a ∈ B x ↔ a ∈ B y := by
    rw [← List.mem_toFinset,he,List.mem_toFinset]
  refine le_of_not_gt fun hy => ?_
  by_cases hd : D
  · have hv := (h x y).mp ((hi y).mpr ((h y y).mpr (Or.inr (Or.inr ⟨rfl,hd⟩))))
    simp only [hd,and_true] at hv
    have hp : x.val = 2 ∧ y.val = 0 := by omega
    let z : Fin n := ⟨1,by omega⟩
    have hz : z.val = 1 := rfl
    have hw := (h x z).mp ((hi z).mpr ((h y z).mpr (Or.inl (by omega))))
    simp only [hd,and_true] at hw
    omega
  · have hv := (h x x).mp ((hi x).mpr ((h y x).mpr (Or.inl hy)))
    simp only [hd,and_false,or_false] at hv
    omega

theorem Rule.col_le (h : Rule B D) {x y : Fin n} (he : sources B x = sources B y) :
    x ≤ y := by
  have hi (a : Fin n) : x ∈ B a ↔ y ∈ B a := by
    have hf (z : Fin n) : z ∈ B a ↔ a ∈ sources B z := by simp [sources]
    rw [hf x,he,← hf y]
  refine le_of_not_gt fun hy => ?_
  by_cases hd : D
  · have hv := (h x y).mp ((hi x).mp ((h x x).mpr (Or.inr (Or.inr ⟨rfl,hd⟩))))
    simp only [hd,and_true] at hv
    have hp : x.val = 2 ∧ y.val = 0 := by omega
    let z : Fin n := ⟨1,by omega⟩
    have hz : z.val = 1 := rfl
    have hw := (h z y).mp ((hi z).mp ((h z x).mpr (Or.inl (by omega))))
    simp only [hd,and_true] at hw
    omega
  · have hv := (h y y).mp ((hi y).mp ((h y x).mpr (Or.inl hy)))
    simp only [hd,and_false,or_false] at hv
    omega

theorem Rule.fixed (h : Rule B D) :
    (labels B).left = id ∧ (labels B).right = id := by
  rw [labels_eq]
  obtain ⟨hl,hr⟩ := MomentTwin.canonical_valid B
  exact ⟨funext fun x => le_antisymm (h.row_le (hl x).symm) (h.row_le (hl x)),
    funext fun x => le_antisymm (h.col_le (hr x).symm) (h.col_le (hr x))⟩

theorem Rule.total (h : Rule B D) : count B (labels B) = walks B := by
  have hi : (reps (id : Fin n → Fin n)).toFinset = univ := by
    ext a
    exact ((reps_spec id).2 a).trans ⟨fun _ => mem_univ _,fun _ => rfl⟩
  rw [count_eq,h.fixed.1,h.fixed.2,hi]
  simp only [inter_univ,walks]

end DyadicRank.StoredChain.Gap
