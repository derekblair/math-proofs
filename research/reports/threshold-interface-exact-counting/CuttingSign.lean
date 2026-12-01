import Lean
namespace CuttingSign
def total : List (Int × Int) → Int
  | [] => 0
  | e::es => e.1 * e.2 + total es
theorem nonneg (xs : List (Int × Int))
    (hw : ∀ e ∈ xs, 0 < e.1) (hv : ∀ e ∈ xs, 0 ≤ e.2) : 0 ≤ total xs := by
  induction xs with
  | nil => decide
  | cons e es ih =>
    have ha : 0 ≤ e.1 := Int.le_of_lt (hw e (by simp))
    have hb : 0 ≤ e.2 := hv e (by simp)
    have hr : 0 ≤ total es := ih (by intro x hx; exact hw x (by simp [hx])) (by intro x hx; exact hv x (by simp [hx]))
    exact Int.add_nonneg (Int.mul_nonneg ha hb) hr
theorem pos (xs : List (Int × Int))
    (hw : ∀ e ∈ xs, 0 < e.1) (hv : ∀ e ∈ xs, 0 ≤ e.2)
    (hp : ∃ e ∈ xs, 0 < e.2) : 0 < total xs := by
  induction xs with
  | nil => simp at hp
  | cons e es ih =>
    have hwt : ∀ x ∈ es, 0 < x.1 := by intro x hx; exact hw x (by simp [hx])
    have hvt : ∀ x ∈ es, 0 ≤ x.2 := by intro x hx; exact hv x (by simp [hx])
    obtain ⟨x,hx,hpx⟩ := hp
    rcases List.mem_cons.mp hx with rfl | hxm
    · exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos (hw x (by simp)) hpx) (nonneg es hwt hvt)
    · exact Int.add_pos_of_nonneg_of_pos
        (Int.mul_nonneg (Int.le_of_lt (hw e (by simp))) (hv e (by simp)))
        (ih hwt hvt ⟨x,hxm,hpx⟩)
#print axioms pos
end CuttingSign
