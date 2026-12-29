import MathProofs.DyadicRank.StoredOrderRank

/-! Every row and column is distinct with either uniform diagonal.
The distinguishing vertex switches when the diagonal changes. -/
noncomputable section
namespace DyadicRank.StoredOrder
open Finset
open Route (Input)
open Sieve.Pinned (sources walks)
open StoredQuot (labels labels_eq reps reps_spec count count_eq)
open StoredCover (loops)
variable {n : ℕ} {B : Input n} {D : Prop}

def Rule (B : Input n) (D : Prop) : Prop :=
  ∀ x y, y ∈ B x ↔ x < y ∨ x = y ∧ D

theorem strict_rule (n : ℕ) : Rule (tournament n) False := by
  intro x y
  simp [arc]

theorem closed_rule (n : ℕ) : Rule (loops (tournament n)) True := by
  intro x y
  simp [loops,arc,eq_comm,or_comm]

theorem Rule.row_le (h : Rule B D) {x y : Fin n}
    (he : (B x).toFinset = (B y).toFinset) : x ≤ y := by
  have hi (a : Fin n) : a ∈ B x ↔ a ∈ B y := by
    rw [← List.mem_toFinset,he,List.mem_toFinset]
  by_cases hd : D
  · have hy := (h x y).mp ((hi y).mpr ((h y y).mpr (Or.inr ⟨rfl,hd⟩)))
    exact hy.elim le_of_lt (fun t => t.1.le)
  · refine le_of_not_gt fun hy => ?_
    have hx := (h x x).mp ((hi x).mpr ((h y x).mpr (Or.inl hy)))
    exact hx.elim (lt_irrefl x) (fun t => hd t.2)

theorem Rule.col_le (h : Rule B D) {x y : Fin n} (he : sources B x = sources B y) :
    x ≤ y := by
  have hi (a : Fin n) : x ∈ B a ↔ y ∈ B a := by
    have hf (z : Fin n) : z ∈ B a ↔ a ∈ sources B z := by simp [sources]
    rw [hf x,he,← hf y]
  by_cases hd : D
  · have hy := (h x y).mp ((hi x).mp ((h x x).mpr (Or.inr ⟨rfl,hd⟩)))
    exact hy.elim le_of_lt (fun t => t.1.le)
  · refine le_of_not_gt fun hy => ?_
    have hx := (h y y).mp ((hi y).mp ((h y x).mpr (Or.inl hy)))
    exact hx.elim (lt_irrefl y) (fun t => hd t.2)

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

end DyadicRank.StoredOrder
