import MathProofs.SchreierDipole.DoubleChart
import MathProofs.SchreierDipole.MultiCoeffs

namespace SchreierDipole.Double
open Affine Rail Table
open scoped IsMulCommutative

universe u
variable {G : Type u} [Group G] [IsMulCommutative (commutator G)]
    {H : Subgroup G} {x y g : G}

theorem separate (m : Strip.Exact (periods H x y) (7,2,1)) (g : G)
    {i j : ℕ} (hi : i < 7) (hj : j < 7) {a b : Fiber H}
    (he : col H x y g i a = col H x y g j b) : i = j ∧ a = b := by
  have e : i = j := by
    have mem : ((j,0) : Site) - ((i,0) : Site) ∈ periods H x y := by
      obtain ⟨c,rfl⟩ := coord_surj H a
      obtain ⟨d,rfl⟩ := coord_surj H b
      rw [col,col,site_coord,site_coord,coset_eq] at he
      refine ⟨_,he,?_⟩
      simp only [map_mul,map_inv,of_derived,one_mul,marked,Prod.snd_sub,Prod.fst_sub,sub_zero,map_pow,
        zpow_zero,mul_inv_rev]
      rw [mul_comm (Abelianization.of g),mul_assoc,mul_comm _ (Abelianization.of g)⁻¹]
      group
    have eq := (m _ _).mp mem
    simp [Strip.key] at eq
    omega
  subst j
  exact ⟨rfl,site_inj _ _ _ _ he⟩

namespace Picture
variable (d : Picture H x y g)

def diagram (m : Strip.Exact (periods H x y) (7,2,1)) : Diagram d.s (Edge H x y) where
  site := col H x y g
  sep hi hj := separate m g hi hj
  symm := edge_symm _ _ _
  link := by
    intro i j a b hi c h
    match c with
    | 0 =>
      obtain ⟨rfl,rfl⟩ := h
      exact .inl rfl
    | 1 =>
      obtain ⟨rfl,rfl⟩ := h
      right
      left
      split
      · subst i; exact d.wrap _
      · rw [Nat.mod_eq_of_lt (show i+1 < 7 by omega),horizontal]
    | _+2 =>
      obtain ⟨rfl,rfl⟩ := h
      exact .inr (.inr (d.north i hi a))

theorem face_test (H : Subgroup G) (x y g : G) (i : ℕ)
    (z : Coset H) (h : move H x z = col H x y g i 0) :
    mark H x y (g*x^i) = 0 ↔
      move H x (move H y z) = move H y (col H x y g i 0) := by
  let r := g*x^i
  have e : z = site H x y (r*x⁻¹) 0 := by
    rw [← Radius.move_back H x z,h,col,move_site]
  rw [e,move_site,move_site,← Return.last,zero_add]
  change mark H x y r = 0 ↔ site H x y (r*y) (mark H x y r) = move H y (site H x y r 0)
  rw [move_site,(site_inj _ _ _ _).eq_iff]

theorem start (i : ℕ) (hi : i < 7) :
    move H y (col H x y g i 0) = col H x y g ((i+5)%7) (off H d.s i) := by
  rw [d.north i hi]
  simp

theorem internal (i : ℕ) (hi : i < 6) (he : i ≠ 1) :
    mark H x y (g*x^(i+1)) = 0 ↔ off H d.s i = off H d.s (i+1) := by
  rw [face_test H x y g _ _ (d.east i hi 0),d.start i (by omega),d.start (i+1) (by omega),
    d.east _ (by omega),show (i+5)%7+1 = (i+1+5)%7 by omega]
  exact (site_inj _ _ _ _).eq_iff

theorem second :
    mark H x y (g*x^2) = 0 ↔ d.s.U (off H d.s 1) + off H d.s 7 = off H d.s 2 := by
  rw [face_test H x y g _ _ (d.east 1 (by decide) 0),d.start 1 (by decide),d.start 2 (by decide)]
  change move H x (col H x y g 6 _) = _ ↔ _
  rw [d.wrap]
  exact (site_inj _ _ _ _).eq_iff

theorem initial :
    mark H x y (g*x^0) = 0 ↔
    d.s.U (off H d.s 0) + d.s.V (off H d.s 7) = d.s.U (off H d.s 6) := by
  let t := d.s.U.symm (-off H d.s 7)
  have h : move H x (col H x y g 6 t) = col H x y g 0 0 := by simp [d.wrap,t]
  rw [face_test H x y g _ _ h,d.north 6 (by decide),d.start 0 (by decide)]
  change move H x (col H x y g 4 (d.s.V t + off H d.s 6)) = col H x y g 5 _ ↔ _
  rw [d.east 4 (by decide)]
  change col H x y g 5 _ = col H x y g 5 _ ↔ _
  rw [(show Function.Injective (col H x y g 5) from site_inj _ _ _ _).eq_iff,
    ← d.s.U.injective.eq_iff,map_add,d.s.compat,show d.s.U t = -off H d.s 7 by simp [t],map_neg]
  rw [eq_comm,eq_neg_add_iff_add_eq,add_comm (d.s.V _)]


theorem shiftU (a : Fiber H) :
    d.s.shift 2 3 (d.s.U a) = d.s.U (d.s.shift 2 3 a) := by
  have e (b : Fiber H) : d.s.shift 1 0 b = d.s.U b := by simp [Space.shift]
  rw [← e,← e,← Space.compound,← Space.compound]

theorem shiftV (a : Fiber H) :
    d.s.shift 2 3 (d.s.V a) = d.s.V (d.s.shift 2 3 a) := by
  have e (b : Fiber H) : d.s.shift 0 1 b = d.s.V b := by simp [Space.shift]
  rw [← e,← e,← Space.compound,← Space.compound]

def matchFace (i : ℕ) (p : Poly) :=
    p.val d.s = 0 ↔ mark H x y (g*x^i) = 0

theorem tests : d.matchFace 0 p0 ∧ d.matchFace 1 p1 ∧ d.matchFace 2 p2 ∧
    d.matchFace 3 p3 ∧ d.matchFace 4 p4 ∧ d.matchFace 5 p5 ∧ d.matchFace 6 p6 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    unfold matchFace
    rw [← (d.s.shift 2 3).injective.eq_iff,map_zero]
    first | rw [d.initial] | rw [d.second] |
      rw [d.internal 0 (by decide) (by decide)] | rw [d.internal 2 (by decide) (by decide)] |
      rw [d.internal 3 (by decide) (by decide)] | rw [d.internal 4 (by decide) (by decide)] |
      rw [d.internal 5 (by decide) (by decide)]
    simp [p0,p1,p2,p3,p4,p5,p6,off,Poly.val,Poly.var,Poly.row,Row.val,lookup,
      show ∀ a, d.s.shift 0 0 a = a by simp [Space.shift],
      show ∀ a, d.s.shift 1 0 a = d.s.U a by simp [Space.shift],
      show ∀ a, d.s.shift 0 1 a = d.s.V a by simp [Space.shift],
      d.shiftU,d.shiftV,sub_eq_zero]

end Picture
end SchreierDipole.Double
