import MathProofs.SchreierDipole.Klein
import MathProofs.SchreierDipole.DoublePaths

namespace SchreierDipole.Double
open Affine Rail
open scoped IsMulCommutative

universe u
variable {G : Type u} [Group G] [IsMulCommutative (commutator G)]
  (H : Subgroup G) (x y : G)

theorem wind (r t d : G) (h : H)
    (e : Abelianization.of (h : G) = Abelianization.of (r*d*t⁻¹)) :
    ∃ c, ∀ a, move H d (site H x y r a) = site H x y t (linear H h a + c) := by
  let z : commutator G := ⟨(h : G)⁻¹ * (r*d*t⁻¹), by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]⟩
  refine ⟨coord H z,fun a => ?_⟩
  obtain ⟨b,rfl⟩ := coord_surj H a
  change move H d (site H x y r (coord H b)) =
    site H x y t (coord H (Affine.conj H h b * z))
  rw [site_coord,move_coset,site_coord,coset_eq]
  simp only [Subgroup.coe_mul,Affine.conj,z]
  convert H.inv_mem h.property using 1
  group

theorem linear_mul (h k : H) (a : Fiber H) :
    linear H (h*k) a = linear H k (linear H h a) := by
  obtain ⟨c,rfl⟩ := coord_surj H a
  change coord H (Affine.conj H _ c) = coord H (Affine.conj H k (Affine.conj H h c))
  congr 1
  apply Subtype.ext
  simp [Affine.conj,mul_assoc]

abbrev col (g : G) (i : ℕ) := site H x y (g*x^i)

def off (s : Space (Fiber H)) (i : ℕ) := (Poly.var i).val s

structure Picture (g : G) where
  s : Space (Fiber H)
  east : ∀ i, i < 6 → ∀ t, move H x (col H x y g i t) = col H x y g (i+1) t
  wrap : ∀ t, move H x (col H x y g 6 t) = col H x y g 0 (s.U t + off H s 7)
  north : ∀ i, i < 7 → ∀ t, move H y (col H x y g i t) =
    col H x y g ((i+5)%7) ((if i < 2 then s.U.symm (s.V t) else s.V t) + off H s i)

theorem horizontal (g : G) (i : ℕ) (t : Fiber H) :
    move H x (col H x y g i t) = col H x y g (i+1) t := by
  rw [col,col,move_site,mul_assoc,pow_succ]

theorem build [Finite G] (g : G) (m : Strip.Exact (periods H x y) (7,2,1))
    (odd : ¬2 ∣ Nat.card (commutator G)) : Nonempty (Picture H x y g) := by
  have hx := m 0 (7,0)
  have hy := m 0 (2,1)
  rw [sub_zero] at hx hy
  obtain ⟨h,eh⟩ := representative H x y (hx.mpr (by decide))
  obtain ⟨k,ek⟩ := representative H x y (hy.mpr (by decide))
  have ex : Abelianization.of (h : G) = Abelianization.of x ^ 7 := by
    simpa [marked] using eh
  have ey : Abelianization.of (k : G) = Abelianization.of y * Abelianization.of x ^ 2 := by
    simpa [marked] using ek
  let U := linear H h
  let V := linear H k
  obtain ⟨c,hc⟩ := wind H x y (g*x^6) (g*x^0) x h (by
    rw [ex,pow_zero,mul_one,mul_assoc g,← pow_succ]
    simp [mul_assoc])
  have north : ∀ i : ℕ, ∃ d, i < 7 → ∀ t, move H y (col H x y g i t) =
      col H x y g ((i+5)%7) ((if i < 2 then U.symm (V t) else V t) + d) := by
    intro i
    by_cases hi : i < 2
    · have eq : Abelianization.of ((k*h⁻¹ : H) : G) =
          Abelianization.of (g*x^i*y*(g*x^((i+5)%7))⁻¹) := by
        simp only [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,map_pow,ex,ey,
          Nat.mod_eq_of_lt (show i+5 < 7 by omega)]
        rw [mul_inv_eq_iff_eq_mul,eq_comm,mul_assoc,mul_comm _ (Abelianization.of x ^ 7),
          ← mul_assoc,mul_inv_eq_iff_eq_mul,
          pow_add,show (7 : ℕ) = 2+5 by decide,pow_add]
        ac_rfl
      obtain ⟨d,hd⟩ := wind H x y _ _ _ _ eq
      refine ⟨d,fun _ t => ?_⟩
      simp only [hi,ite_true]
      exact (hd t).trans (congrArg (fun a => col H x y g ((i+5)%7) (a+d)) (linear_mul H k h⁻¹ t))
    · by_cases hj : i < 7
      · have eq : Abelianization.of (k : G) =
            Abelianization.of (g*x^i*y*(g*x^((i+5)%7))⁻¹) := by
          simp only [map_mul,map_inv,map_pow,ey,show (i+5)%7 = i-2 by omega]
          nth_rw 1 [show i = i-2+2 by omega]
          rw [pow_add,eq_comm,mul_inv_eq_iff_eq_mul]
          ac_rfl
        obtain ⟨d,hd⟩ := wind H x y _ _ _ _ eq
        exact ⟨d,fun _ t => by simpa only [hi,ite_false] using hd t⟩
      · exact ⟨0,fun e => (hj e).elim⟩
  let D (i : ℕ) := if i = 7 then c else (north i).choose
  let T := (2 : ℕ) • U + (3 : ℕ) • V
  let s : Space (Fiber H) :=
    ⟨U,V,One.commutes H h k,fun i => T.symm (D i),odd_of_half (One.half H odd)⟩
  have applied (i : ℕ) (hi : i < 8) : off H s i = D i := by
    rw [off,Poly.val_var _ _ hi]
    exact T.apply_symm_apply _
  refine ⟨s,fun i _ t => horizontal _ _ _ g i t,?_,?_⟩
  · intro t
    rw [applied _ (by decide)]
    exact hc _
  · intro i hi t
    rw [applied i (by omega),show D i = (north i).choose by simp [D,show i ≠ 7 by omega]]
    exact (north i).choose_spec hi t

end SchreierDipole.Double
