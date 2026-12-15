import MathProofs.SchreierDipole.RailEffect
import MathProofs.SchreierDipole.Wrap
import MathProofs.SchreierDipole.FromPlane

/-! Coordinates at four outer sites with the first mark of order two.
The two rails on each side meet at the same pair of sites. -/
namespace SchreierDipole.Rail
open Affine
open scoped IsMulCommutative

variable {G : Type*} [Group G] (H : Subgroup G) (x y : G)

def face : commutator G := ⟨x⁻¹*y*x*y⁻¹,by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker]
  simp [mul_comm,mul_left_comm,mul_assoc]⟩

def conjugate (g : G) (c : commutator G) : commutator G :=
  ⟨g*c*g⁻¹,(inferInstance : (commutator G).Normal).conj_mem c c.property _⟩

variable [IsMulCommutative (commutator G)]

def site (g : G) (a : Fiber H) : Coset H := move H g (One.home H x y a)

theorem site_coord (g : G) (a : commutator G) :
    site H x y g (coord H a) = coset H ((a : G)*g) := by
  rw [site,One.home_coord,move_coset]

theorem site_inj (g : G) : Function.Injective (site H x y g) := by
  intro a b e
  apply One.home_inj H x y
  exact (Radius.move_back H g _).symm.trans
    ((congrArg (move H g⁻¹) e).trans (Radius.move_back H g _))

theorem move_site (g s : G) (a : Fiber H) :
    move H s (site H x y g a) = site H x y (g*s) a := by
  obtain ⟨c,rfl⟩ := coord_surj H a
  rw [site_coord,move_coset,site_coord,mul_assoc]

theorem site_gain (g : G) (a : Fiber H) (c : commutator G) :
    site H x y g (a + coord H (conjugate g c)) = site H x y (g * c) a := by
  obtain ⟨b,rfl⟩ := coord_surj H a
  change site H x y g (coord H (b * conjugate g c)) = _
  rw [site_coord,site_coord]
  simp [conjugate,mul_assoc]

def mark (g : G) : Fiber H := coord H (conjugate g (face x y))

structure Return (H : Subgroup G) (x y : G) [IsMulCommutative (commutator G)] where
  T : AddAut (Fiber H)
  u : G → Fiber H
  step : ∀ g a, site H x y g (T a + u g) = site H x y (g*x*x) a

theorem returns (h : ((2,0) : Site) ∈ periods H x y) : Nonempty (Return H x y) := by
  obtain ⟨k,hk⟩ := representative H x y h
  have hh : Abelianization.of (k : G) = Abelianization.of x * Abelianization.of x := by
    simpa [marked,pow_two] using hk
  let r (g : G) : commutator G := ⟨(k : G)⁻¹ * g * x * x * g⁻¹,by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker]
    simp only [map_mul,map_inv,hh]
    rw [mul_assoc _ _ (Abelianization.of x), mul_assoc _ (Abelianization.of g),
      mul_comm (Abelianization.of g) (Abelianization.of x * Abelianization.of x)]
    group⟩
  refine ⟨linear H k,fun g => coord H (r g),?_⟩
  intro g a
  obtain ⟨c,rfl⟩ := coord_surj H a
  change site H x y g (coord H (Affine.conj H k c * r g)) = _
  rw [site_coord,site_coord,coset_eq]
  simp only [Subgroup.coe_mul,Affine.conj,r]
  convert k.property using 1
  group

variable {H x y} (s : Return H x y)

namespace Return

theorem ux (g : G) : s.u (g*x) = s.u g := by
  apply site_inj H x y (g*x)
  have e := congrArg (move H x) (s.step g 0)
  rw [map_zero,zero_add,move_site,move_site] at e
  have f := s.step (g*x) 0
  rw [map_zero,zero_add] at f
  exact f.trans e.symm

theorem middle (g : G) (a : Fiber H) :
    site H x y (g*x⁻¹*y) (s.T a + (s.u g + mark H x y (g*x⁻¹))) =
      site H x y (g*y*x) a := by
  rw [← add_assoc,mark]
  have h := congrArg (move H y) (site_gain H x y (g*x⁻¹) (s.T a + s.u g) (face x y))
  rw [move_site,move_site] at h
  rw [h,show g*x⁻¹ * (face x y : G) * y = g*x⁻¹*x⁻¹*y*x by simp [face,mul_assoc]]
  have l := s.step (g*x⁻¹*x⁻¹) a
  have left (b : G) : s.u (b*x⁻¹) = s.u b := by simpa using (s.ux (b*x⁻¹)).symm
  rw [left,left,inv_mul_cancel_right,inv_mul_cancel_right] at l
  rw [← move_site,← move_site,l,move_site,move_site]

theorem last (g : G) (a : Fiber H) :
    site H x y (g*y) (a + mark H x y g) = site H x y (g*x⁻¹*y*x) a := by
  have e := congrArg (move H y) (site_gain H x y g a (face x y))
  rw [move_site,move_site,show g * (face x y : G) * y = g*x⁻¹*y*x by simp [face,mul_assoc]] at e
  exact e

theorem uy (g : G) : s.u (g*y) = s.u g + mark H x y (g*x⁻¹) + mark H x y g := by
  apply site_inj H x y (g*y)
  have e := congrArg (move H x) (s.middle g 0)
  rw [map_zero,zero_add,move_site,move_site] at e
  have f := s.step (g*y) 0
  rw [map_zero,zero_add] at f
  rw [f,← e,last]

theorem shift (g : G) : s.T (mark H x y g) = mark H x y (g*x⁻¹*x⁻¹) := by
  let t := g*x⁻¹*x⁻¹
  have u : s.u t = s.u g := by simpa [t] using ((s.ux (t*x)).trans (s.ux t)).symm
  have k := s.step t (mark H x y g)
  rw [u,show t*x*x = g by unfold t;group] at k
  have m := site_gain H x y g 0 (face x y)
  rw [zero_add] at m
  rw [mark,m] at k
  have e := congrArg (move H (face x y : G)) (s.step t 0)
  rw [map_zero,zero_add,u,move_site,move_site,show t*x*x = g by unfold t;group] at e
  rw [← e,← site_gain,add_comm] at k
  exact add_left_cancel (site_inj H x y t k)

end Return
end SchreierDipole.Rail
