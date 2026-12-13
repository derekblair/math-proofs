import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import MathProofs.SchreierDipole.Grid

namespace SchreierDipole

variable {G : Type*} [Group G] (H : Subgroup G)

/-- Right cosets, with the representatives multiplied on their right. -/
abbrev Coset := Quotient (QuotientGroup.rightRel H)

def coset (x : G) : Coset H := Quotient.mk _ x

theorem coset_eq (a b : G) : coset H a = coset H b ↔ b * a⁻¹ ∈ H :=
  Quotient.eq.trans QuotientGroup.rightRel_apply

def move (x : G) : Coset H → Coset H :=
  Quotient.map (· * x) fun a b h => by
    apply QuotientGroup.rightRel_apply.mpr
    rw [show b * x * (a * x)⁻¹ = b * a⁻¹ by group]
    exact QuotientGroup.rightRel_apply.mp h

@[simp] theorem move_coset (x a : G) : move H x (coset H a) = coset H (a * x) := rfl

def Edge (x y : G) (u v : Vertex (Coset H)) : Prop :=
  match u.1, v.1 with
  | false, true => u.2 = v.2 ∨ move H x u.2 = v.2 ∨ move H y u.2 = v.2
  | true, false => v.2 = u.2 ∨ move H x v.2 = u.2 ∨ move H y v.2 = u.2
  | _, _ => False

theorem edge_symm (x y : G) {u v : Vertex (Coset H)} : Edge H x y u v → Edge H x y v u := by
  rcases u with ⟨_ | _, a⟩ <;> rcases v with ⟨_ | _, b⟩ <;> exact id

def Proper (x y : G) : Prop :=
  ∀ a : Coset H, a ≠ move H x a ∧ a ≠ move H y a ∧ move H x a ≠ move H y a

/-- Image of the stabilizer in the abelianization. No normality of H is needed. -/
abbrev stabilizerImage := H.map Abelianization.of

def marked (x y : G) (p : Site) : Abelianization G :=
  Abelianization.of y ^ p.2 * Abelianization.of x ^ p.1

def Clear (x y : G) : Prop :=
  ∀ d : Site, Near d → marked x y d ∈ stabilizerImage H → d = 0

variable (x y : G)

def rep (p : Site) : G := y ^ p.2 * x ^ p.1

theorem rep_marked (p : Site) : Abelianization.of (rep x y p) = marked x y p := by
  simp [rep, marked]

theorem marked_sub (p q : Site) :
    marked x y (p - q) = marked x y p * (marked x y q)⁻¹ := by
  simp only [marked, Prod.fst_sub, Prod.snd_sub, zpow_sub, mul_inv_rev]
  ac_rfl

theorem east_rep (p : Site) : rep x y p * x = rep x y (p + (1, 0)) := by
  simp [rep, zpow_add, mul_assoc]

/-- The correction on the vertical edge is in the actual derived group. -/
def correction (p : Site) : commutator G :=
  ⟨rep x y p * y * (rep x y (p + (0, 1)))⁻¹, by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    simp only [map_mul, map_inv, rep_marked]
    apply mul_inv_eq_one.mpr
    simp [marked, zpow_add, mul_comm, mul_left_comm]⟩

theorem of_derived (a : commutator G) : Abelianization.of (a : G) = 1 := by
  rw [← MonoidHom.mem_ker, Abelianization.ker_of]
  exact a.property

open scoped IsMulCommutative
variable [IsMulCommutative (commutator G)]

abbrev cap := H.comap (commutator G).subtype

abbrev Fiber := Additive ((commutator G) ⧸ cap H)

def coord (a : commutator G) : Fiber H :=
  Additive.ofMul (QuotientGroup.mk a)

theorem coord_eq (a b : commutator G) :
    coord H a = coord H b ↔ (b : G) * (a : G)⁻¹ ∈ H := by
  rw [eq_comm]
  change (QuotientGroup.mk b : (commutator G) ⧸ cap H) = QuotientGroup.mk a ↔ _
  rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
  rfl

def sheet (p : Site) (u : Fiber H) : Coset H :=
  Quotient.lift (fun a : commutator G => coset H ((a : G) * rep x y p)) (by
    intro a b hab
    rw [coset_eq, show (b : G) * rep x y p * ((a : G) * rep x y p)⁻¹ =
      (b : G) * (a : G)⁻¹ by group]
    exact (coord_eq H a b).mp (Quotient.sound hab)) u.toMul

omit [IsMulCommutative (commutator G)] in
theorem coord_surj (u : Fiber H) : ∃ a, coord H a = u :=
  QuotientGroup.mk_surjective u.toMul

@[simp] theorem sheet_coord (p : Site) (a : commutator G) :
    sheet H x y p (coord H a) = coset H ((a : G) * rep x y p) := rfl

theorem separation {safe : Site → Prop}
    (clear : ∀ d, safe d → marked x y d ∈ stabilizerImage H → d = 0) {p q : Site} {u v : Fiber H}
    (near : safe (p - q)) (he : sheet H x y p u = sheet H x y q v) :
    p = q ∧ u = v := by
  obtain ⟨a, rfl⟩ := coord_surj H u
  obtain ⟨b, rfl⟩ := coord_surj H v
  rw [sheet_coord, sheet_coord, coset_eq] at he
  have hz : p - q = 0 := by
    apply clear _ near
    refine ⟨_, H.inv_mem he, ?_⟩
    simp only [map_inv, map_mul, of_derived, one_mul, rep_marked, marked_sub,
      mul_inv_rev, inv_inv, inv_one, mul_one]
  obtain rfl := sub_eq_zero.mp hz
  refine ⟨rfl, (coord_eq H a b).mpr ?_⟩
  rw [show (b : G) * rep x y p * ((a : G) * rep x y p)⁻¹ =
      (b : G) * (a : G)⁻¹ by group] at he
  exact he

/-- A grid in the actual graph. The vertical correction is inserted
on the left of the new representative, so no translate of a vanishing
relation in the fiber has to vanish. -/
def chart (safe : Site → Prop)
    (clear : ∀ d, safe d → marked x y d ∈ stabilizerImage H → d = 0) :
    Grid (Coset H) (Fiber H) (Edge H x y) safe where
  sheet := sheet H x y
  lamp p := coord H (correction x y p)
  separate := separation H x y clear
  symm := edge_symm H x y
  stay _ _ := Or.inl rfl
  east p u := by
    obtain ⟨a, rfl⟩ := coord_surj H u
    refine Or.inr (Or.inl ?_)
    change coset H ((a : G) * rep x y p * x) = coset H ((a : G) * rep x y (p + (1, 0)))
    rw [mul_assoc, east_rep]
  north p u := by
    obtain ⟨a, rfl⟩ := coord_surj H u
    refine Or.inr (Or.inr ?_)
    change coset H ((a : G) * rep x y p * y) =
      coset H ((a : G) * (rep x y p * y * (rep x y (p + (0, 1)))⁻¹) * rep x y (p + (0, 1)))
    congr 1
    group

def grid (clear : Clear H x y) : Grid (Coset H) (Fiber H) (Edge H x y) :=
  chart H x y Near clear

end SchreierDipole
