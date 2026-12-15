import MathProofs.RankC4.Histogram

/-! Count matching projections by translating a single coordinate. -/
noncomputable section
namespace RankC4
open Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {t : ℕ}

def coincide (x y : Label K t) (r : K) : ℤ :=
  ∑ z, if dot z y = dot z x + r then 1 else 0

lemma equal_fibers (x y : Label K t) (h : x ≠ y) (r : K) :
    coincide x y 0 = coincide x y r := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  let d : Label K t := fun j => if i = j then r / (y i - x i) else 0
  have hd : dot d y = dot d x + r := by
    have hn := sub_ne_zero.mpr hi.symm
    simp [dot, d, ite_mul]
    field_simp
    ring
  apply Fintype.sum_equiv (Equiv.addRight d)
  intro z
  have he (w : Label K t) : dot (z + d) w = dot z w + dot d w := by
    rw [dot_comm, dot_add, dot_comm w, dot_comm w]
  simp only [Equiv.coe_addRight, he, hd, add_zero, ← add_assoc, add_left_inj]

theorem collision (x y : Label K t) :
    (Fintype.card K : ℤ) * coincide x y 0 =
      Fintype.card (Label K t) + (if x = y then
        ((Fintype.card K : ℤ) - 1) * Fintype.card (Label K t) else 0) := by
  by_cases h : x = y
  · subst y
    simp [coincide]
    ring
  rw [ite_eq_right h, add_zero]
  calc
    _ = ∑ r : K, coincide x y r := by simp [← equal_fibers x y h]
    _ = _ := by
      unfold coincide
      rw [sum_comm]
      have e (z : Label K t) (r : K) :
          dot z y = dot z x + r ↔ dot z y - dot z x = r := by
        rw [sub_eq_iff_eq_add']
      simp [e]

end RankC4
