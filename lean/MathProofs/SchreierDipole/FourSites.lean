import MathProofs.SchreierDipole.Corners

namespace SchreierDipole.Rail
open Affine
open scoped IsMulCommutative

universe u
variable {G : Type u} [Group G] [IsMulCommutative (commutator G)]
  (H : Subgroup G) (x y : G)

def corner : ℕ → Site
  | 0 => (0,0)
  | 1 => (-1,0)
  | 2 => (0,1)
  | _+3 => (-1,1)

def atCorner (g : G) : ℕ → G
  | 0 => g
  | 1 => g*x⁻¹
  | 2 => g*y
  | _+3 => g*x⁻¹*y

omit [IsMulCommutative (commutator G)] in
theorem images (g : G) (i : ℕ) :
    Abelianization.of (atCorner x y g i) = Abelianization.of g * marked x y (corner i) := by
  match i with
  | 0 | 1 | 2 | _+3 => simp [atCorner,marked,corner,mul_comm,mul_left_comm,mul_assoc]

def Four (L : AddSubgroup Site) :=
  ∀ i j, i < 4 → j < 4 → corner j - corner i ∈ L → i = j

theorem distinct (four : Four (periods H x y)) (g : G) {i j : ℕ} {a b : Fiber H}
    (hi : i < 4) (hj : j < 4)
    (eq : site H x y (atCorner x y g i) a = site H x y (atCorner x y g j) b) :
    i = j ∧ a = b := by
  have h : i = j := by
    apply four i j hi hj
    obtain ⟨r,rfl⟩ := coord_surj H a
    obtain ⟨s,rfl⟩ := coord_surj H b
    rw [site_coord,site_coord,coset_eq] at eq
    refine ⟨_,eq,?_⟩
    rw [map_mul,map_inv,map_mul,map_mul,of_derived,of_derived,images,images,one_mul,one_mul,
      marked_sub,mul_inv_rev]
    rw [mul_comm (Abelianization.of g),mul_assoc, mul_comm _ (Abelianization.of g)⁻¹]
    group
  subst j
  exact ⟨rfl,site_inj _ _ _ _ eq⟩

theorem four_exact {L : AddSubgroup Site} {m : ℤ} (hm : m = 0 ∨ m = 1)
    (e : Strip.Exact L (2,m,2)) : Four L := by
  intro i j hi hj h
  have law : ∀ i j : Fin 4, Strip.key (2,m,2) (corner i.val) =
      Strip.key (2,m,2) (corner j.val) → i.val = j.val := by
    rcases hm with rfl|rfl <;> decide
  exact law ⟨i,hi⟩ ⟨j,hj⟩ ((e _ _).mp h)

namespace Return
variable {H x y} (s : Return H x y)

def lamps (g : G) : ℕ → Fiber H
  | 0 => s.u g
  | 1 => 0
  | 2 => s.u g + mark H x y (g*x⁻¹)
  | _+3 => mark H x y g

def window (four : Four (periods H x y)) (g : G) :
    Window (Edge H x y) .rail (values s.T (s.lamps g)) where
  site i := site H x y (atCorner x y g i)
  sep hi hj e := distinct H x y four g (of_decide_eq_true hi) (of_decide_eq_true hj) e
  symm := edge_symm H x y
  stay _ _ := .inl rfl
  east i a he := by
    refine Or.inr (Or.inr ?_)
    have hi : i < 2 := of_decide_eq_true he
    rw [move_site]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  up i a hi := by
    refine Or.inr (Or.inl ?_)
    change i < 4 at hi
    rw [move_site,show (values s.T (s.lamps g)).f (96+i) = s.lamps g i from
      offset_values _ _ i (by omega)]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · change site H x y (g*x) a = site H x y (g*x⁻¹) (s.T a + s.u g)
      have h := congrArg (move H x⁻¹) (s.step g a)
      rw [move_site,move_site,mul_inv_cancel_right] at h
      exact h.symm
    · change site H x y (g*x⁻¹*x) a = site H x y g (a+0)
      rw [inv_mul_cancel_right,add_zero]
    · exact (s.middle g a).symm
    · exact (last g a).symm

variable [Finite G]

theorem force (root : Reject.{u} []) (four : Four (periods H x y))
    (odd : ¬2 ∣ Nat.card (commutator G)) (no : ¬Dyadic (Edge H x y)) (g : G) :
    s.u g ≠ 0 ∧ mark H x y (g*x⁻¹) = mark H x y g ∧
      (s.T (mark H x y g) = mark H x y g → mark H x y g = 0 ∨ s.u g + mark H x y g = 0) := by
  have h := effect root (s.window four g) no (One.half H odd)
  rw [offset_values _ _ 0 (by decide),offset_values _ _ 2 (by decide),
    offset_values _ _ 3 (by decide)] at h
  exact ⟨h.1,add_left_cancel h.2.1,h.2.2⟩

end Return
end SchreierDipole.Rail
