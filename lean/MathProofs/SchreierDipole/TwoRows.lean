import MathProofs.SchreierDipole.Translations
import MathProofs.SchreierDipole.DoubleChart

/-! Root the two-row window at an arbitrary coset. The difference of
the two local offsets is exactly the conjugated face coordinate. -/
namespace SchreierDipole.Slit
open Affine Rail
open scoped IsMulCommutative

universe u
variable {G : Type u} [Group G] [IsMulCommutative (commutator G)]
    {H : Subgroup G} {x y : G}

structure Rows (H : Subgroup G) (x y : G) [IsMulCommutative (commutator G)] where
  T : AddAut (Fiber H)
  u : G → Fiber H
  step : ∀ g t, move H x (site H x y g t) = site H x y g (T t + u g)

theorem rows (m : Strip.Exact (periods H x y) (1,0,2)) : Nonempty (Rows H x y) := by
  have hx := m 0 (1,0)
  rw [sub_zero] at hx
  obtain ⟨h,eh⟩ := representative H x y (hx.mpr (by decide))
  have ex : Abelianization.of (h : G) = Abelianization.of x := by
    simpa [marked] using eh
  have e (g : G) : Abelianization.of (h : G) = Abelianization.of (g*x*g⁻¹) := by
    simp [ex,mul_comm,mul_left_comm,mul_assoc]
  choose u hu using fun g => Double.wind H x y g g x h (e g)
  exact ⟨linear H h,u,hu⟩

theorem across (m : Strip.Exact (periods H x y) (1,0,2)) (g : G) :
    ∃ (V : AddAut (Fiber H)) (c : Fiber H),
      ∀ t, site H x y (g*y*y) t = site H x y g (V t+c) := by
  have hy := m 0 (0,2)
  rw [sub_zero] at hy
  obtain ⟨k,ek⟩ := representative H x y (hy.mpr (by decide))
  have ey : Abelianization.of (k : G) = Abelianization.of y ^ 2 := by
    simpa [marked] using ek
  obtain ⟨c,hc⟩ := Double.wind H x y (g*y) g y k (by
    rw [ey,mul_assoc g y,← pow_two]
    simp [mul_assoc])
  exact ⟨_,c,fun t => (move_site _ _ _ _ _ _).symm.trans (hc t)⟩

theorem separated (m : Strip.Exact (periods H x y) (1,0,2)) (g : G) (a b : Fiber H) :
    site H x y g a ≠ site H x y (g*y) b := by
  intro e
  have bad : ((0,1) : Site) ∈ periods H x y := by
    obtain ⟨r,rfl⟩ := coord_surj H a
    obtain ⟨s,rfl⟩ := coord_surj H b
    rw [site_coord,site_coord,coset_eq] at e
    refine ⟨_,e,?_⟩
    simp [marked,of_derived,mul_assoc]
  have k := m 0 (0,1)
  rw [sub_zero] at k
  exact (by decide : Strip.key (1,0,2) 0 ≠ Strip.key (1,0,2) (0,1)) (k.mp bad)

namespace Rows

variable (s : Rows H x y)

theorem changed (g : G) : s.u (g*y) - s.u g = mark H x y g := by
  let t := s.T.symm (-s.u g)
  have he : s.T t = -s.u g := s.T.apply_symm_apply _
  have e : site H x y g t = site H x y (g*x⁻¹) 0 := by
    have h := congrArg (move H x⁻¹) (s.step g t)
    rwa [Radius.move_back,he,neg_add_cancel,move_site] at h
  have eq := congrArg (move H x) (congrArg (move H y) e)
  rw [move_site,s.step,move_site,move_site,← Return.last,zero_add,he,neg_add_eq_sub] at eq
  exact site_inj _ _ _ _ eq

def lamps (g : G) (i : ℕ) := s.u (if i = 0 then g else g*y)

def window (m : Strip.Exact (periods H x y) (1,0,2)) (g : G) :
    Window (Edge H x y) .slit (values s.T (s.lamps g)) where
  site i := site H x y (if i = 0 then g else g*y)
  sep := by
    intro b i j a t hi hj e
    have h : i < 2 := of_decide_eq_true hi
    have k : j < 2 := of_decide_eq_true hj
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ⟨rfl,site_inj _ _ _ g e⟩
    · exact (separated m g a t e).elim
    · exact (separated m g t a e.symm).elim
    · exact ⟨rfl,site_inj _ _ _ (g*y) e⟩
  symm := edge_symm H x y
  stay _ _ := .inl rfl
  east i a h := by
    have hi : i = 0 := eq_of_beq h
    subst i
    exact .inr (.inr (move_site H x y g y a))
  up i a hi := by
    change i < 2 at hi
    rw [show (values s.T (s.lamps g)).f (96+i) = s.lamps g i from
      offset_values _ _ i (by omega)]
    exact .inr (.inl (s.step _ _))

theorem nz (proper : Proper H x y) (g : G) : s.u g ≠ 0 := by
  intro e
  exact (proper (site H x y g 0)).1 (by simp only [s.step,e,map_zero,add_zero])

theorem trivial [Finite G] (root : Conclusion.{u} [])
    (m : Strip.Exact (periods H x y) (1,0,2)) (proper : Proper H x y)
    (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    (odd : ¬2 ∣ Nat.card (commutator G)) (no : ¬Dyadic (Edge H x y)) :
    ∀ a, s.T a = a := by
  apply fixes gen
  intro g
  have free : Free (values s.T (s.lamps g)) := by
    intro i hi t eq
    rw [run,offset_values _ _ i (by omega)] at eq
    let r := if i = 0 then g else g*y
    exact (proper (site H x y r t)).1 ((s.step r t).trans (congrArg (site H x y r) eq)).symm
  have e := effect (s.window m g) root no free (One.half H odd)
  rw [offset_values _ _ 0 (by decide),offset_values _ _ 1 (by decide)] at e
  rw [← s.changed g]
  exact e

end Rows
end SchreierDipole.Slit
