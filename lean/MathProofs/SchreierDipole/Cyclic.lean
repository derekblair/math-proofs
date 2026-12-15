import MathProofs.SchreierDipole.Klein
import MathProofs.SchreierDipole.CubePaths

namespace SchreierDipole.Rail
open scoped IsMulCommutative

universe u
variable {G : Type u} [Group G] {H : Subgroup G} {x y : G} [IsMulCommutative (commutator G)]

theorem across (m : Strip.Exact (periods H x y) (2,1,2)) (g : G) :
    ∃ c, site H x y (g*y*y) 0 = site H x y (g*x⁻¹) c := by
  have he := m 0 (1,2)
  rw [sub_zero] at he
  obtain ⟨h,hh,hx⟩ := (show marked x y (1,2) ∈ stabilizerImage H from he.mpr (by decide))
  have e : Abelianization.of h = Abelianization.of y * Abelianization.of y *
      Abelianization.of x := by simpa [marked,pow_two] using hx
  let a : commutator G :=
    ⟨h⁻¹ * (g*y*y) * (g*x⁻¹)⁻¹,by
      rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_mul,map_inv,e,map_mul,
        map_mul,map_inv,map_mul,map_inv]
      rw [show Abelianization.of g * Abelianization.of y * Abelianization.of y =
        Abelianization.of y * Abelianization.of y * Abelianization.of g by ac_rfl]
      simp only [mul_inv_rev,inv_inv]
      rw [mul_comm (Abelianization.of x) ((Abelianization.of g)⁻¹)]
      group⟩
  refine ⟨coord H a,?_⟩
  change site H x y _ (coord H 1) = _
  rw [site_coord,site_coord,coset_eq]
  simp only [a,Subgroup.coe_one]
  convert H.inv_mem hh using 1
  group

theorem cyclic [Finite G] (root : Reject.{u} []) (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    (odd : ¬2 ∣ Nat.card (commutator G)) (ab : ¬commutator G ≤ H)
    (m : Strip.Exact (periods H x y) (2,1,2)) : Dyadic (Edge H x y) := by
  by_contra no
  have h := m 0 (2,0)
  rw [sub_zero] at h
  obtain ⟨s⟩ := returns H x y (h.mpr (by decide))
  have four := four_exact (.inr rfl) m
  have r := rigid s root gen four odd no
  obtain ⟨g,hg⟩ := nonzero gen ab
  obtain ⟨c,hc⟩ := across m g
  let u := s.u g
  have z : mark H x y g = -u := eq_neg_of_add_eq_zero_right ((r.2.2 g).2.resolve_left hg)
  have uy : s.u (g*y) = -u := by rw [s.uy,r.2.1,z,show s.u g = u from rfl,add_neg_cancel,zero_add]
  have top (a : Fiber H) :
      site H x y (g*x) a = site H x y (g*x⁻¹) (a+u) := by
    have e := congrArg (move H x⁻¹) (s.step g a)
    rw [r.1,move_site,move_site,mul_inv_cancel_right] at e
    exact e.symm
  have lower (a : Fiber H) :
      site H x y (g*y*x) a = site H x y (g*x⁻¹*y) a := by
    have e := s.middle g a
    rw [r.1,r.2.1,z,show s.u g = u from rfl,add_neg_cancel,add_zero] at e
    exact e.symm
  have meet (a : Fiber H) (e : a-u+mark H x y (g*y) = 0) :
      site H x y (g*x⁻¹*y*y) a = site H x y g (c-u) := by
    have e' := Return.last (H := H) (x := x) (y := y) (g*y) (a-u)
    rw [e,hc] at e'
    have eq := congrArg (move H y) (congrArg (move H x⁻¹)
      (Return.last (H := H) (x := x) (y := y) g a))
    simp only [move_site,mul_inv_cancel_right,z,← sub_eq_add_neg] at eq
    rw [← eq]
    have eq' := congrArg (move H x⁻¹) e'
    rw [move_site,move_site,mul_inv_cancel_right] at eq'
    have l := s.step (g*x⁻¹*x⁻¹) (c-u)
    rw [r.1,inv_mul_cancel_right,inv_mul_cancel_right] at l
    have back (t : G) : s.u (t*x⁻¹) = s.u t := by simpa using (s.ux (t*x⁻¹)).symm
    rw [back,back,show s.u g = u from rfl,sub_add_cancel] at l
    exact eq'.symm.trans l
  apply no
  apply cube (s.window four g) u c (r.2.2 g).1
  · intro a
    exact Or.inr (Or.inl ((move_site _ _ _ _ _ _).trans (top a)))
  · intro a
    right
    left
    change move H x (site H x y (g*x⁻¹) a) = site H x y g a
    rw [move_site,inv_mul_cancel_right]
  · intro a
    exact Or.inr (Or.inl ((move_site _ _ _ _ _ _).trans (lower a)))
  · intro a
    right
    left
    change move H x (site H x y (g*x⁻¹*y) a) = site H x y (g*y) (a-u)
    rw [move_site,sub_eq_add_neg,← z,Return.last]
  · exact Or.inr (Or.inr ((move_site _ _ _ _ _ _).trans hc))
  · rcases (r.2.2 (g*y)).2 with h0|h0
    · right
      refine ⟨Or.inr (Or.inr ((move_site _ _ _ _ _ _).trans (meet u (by rw [h0,sub_self,add_zero])))),
        Or.inr (Or.inr ?_)⟩
      have t := s.step (g*y*y) 0
      rw [map_zero,zero_add,s.uy,r.2.1,h0,add_zero,add_zero,uy] at t
      have f := congrArg (move H x) (congrArg (move H x) hc)
      rw [move_site,move_site,move_site,move_site,inv_mul_cancel_right] at f
      exact (move_site _ _ _ _ _ _).trans (t.trans (f.trans (top c)))
    · left
      rw [uy] at h0
      exact Or.inr (Or.inr ((move_site _ _ _ _ _ _).trans (meet 0 (by rw [zero_sub,h0]))))

end SchreierDipole.Rail
