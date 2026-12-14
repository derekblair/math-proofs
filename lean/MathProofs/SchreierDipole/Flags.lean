import MathProofs.SchreierDipole.Hexagons
import Mathlib.Data.List.Rotate

/-! Vanishing of the six-step winding is a function on the seven sites. -/
namespace SchreierDipole.Double
open Affine Rail
open scoped IsMulCommutative

universe u
variable {G : Type u} [Group G] [IsMulCommutative (commutator G)]
    (H : Subgroup G) (x y g : G)

noncomputable def flag : Bool := by
  classical
  exact decide (mark H x y g ≠ 0)

theorem flagged : flag H x y g = true ↔ mark H x y g ≠ 0 := by
  classical
  simp [flag]

noncomputable def signature := [flag H x y (g*x^0),flag H x y (g*x^1),flag H x y (g*x^2),
  flag H x y (g*x^3),flag H x y (g*x^4),flag H x y (g*x^5),flag H x y (g*x^6)]

theorem member : mark H x y g = 0 ↔ g*(face x y : G)*g⁻¹ ∈ H := by
  rw [eq_comm]
  change coord H 1 = coord H (conjugate g (face x y)) ↔ _
  simp [coord_eq,conjugate]

variable {H x y}

theorem loop (m : Strip.Exact (periods H x y) (7,2,1)) :
    flag H x y (g*x^7) = flag H x y g := by
  have e := m 0 (7,0)
  rw [sub_zero] at e
  obtain ⟨h,eh⟩ := representative H x y (e.mpr (by decide))
  have ex : Abelianization.of (h : G) = Abelianization.of x ^ 7 := by
    simpa [marked] using eh
  have eq : Abelianization.of (g*x^7) = Abelianization.of ((h : G)*g) := by
    rw [map_mul,map_mul,map_pow,ex,mul_comm]
  apply Bool.eq_iff_iff.mpr
  rw [flagged,flagged,mark_eq x y eq,ne_eq,ne_eq,member,member]
  apply not_congr
  rw [show (h : G)*g*(face x y : G)*((h : G)*g)⁻¹ =
      h*(g*(face x y : G)*g⁻¹)*(h : G)⁻¹ by group]
  constructor
  · intro a
    simpa [mul_assoc] using H.mul_mem (H.inv_mem h.property) (H.mul_mem a h.property)
  · exact fun a => H.mul_mem (H.mul_mem h.property a) (H.inv_mem h.property)

theorem turn (m : Strip.Exact (periods H x y) (7,2,1)) :
    signature H x y (g*x) = (signature H x y g).rotate 1 := by
  have e (i : ℕ) : g*x*x^i = g*x^(i+1) := by rw [mul_assoc,← pow_succ']
  simp only [signature,e]
  rw [loop g m]
  simp [List.rotate]

theorem turns (m : Strip.Exact (periods H x y) (7,2,1)) (i : ℕ) :
    signature H x y (g*x^i) = (signature H x y g).rotate i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,← mul_assoc,turn _ m,ih,List.rotate_rotate]

end SchreierDipole.Double
