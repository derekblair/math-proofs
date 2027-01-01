import MathProofs.HasseJump.ExpressionTwoGuard

/-! # A polynomial construction that knows when two colours suffice

The input to the expensive branch is empty if the budget test fails.
In that case a three-colour sweep already certifies its own optimality.
The returned palette can be larger on other failed tests.
-/

namespace HasseJump.Clique.Search.Two
open HasseTreedepth Param Slots.Syntax
open Profiles (target width)

variable (L e : ℕ) (d : Bool) (p : Poset)

def discover : Source :=
  bif test L e p then Parts.assemble d (input L e p) else Band.discover p

theorem success (h : test L e p = true) : discover L e d p = Parts.assemble d p := by
  simp only [discover,input,h,Bool.cond_true]

theorem fallback (h : test L e p = false) : discover L e d p = Band.discover p := by
  rw [discover,h,Bool.cond_false]

theorem discover_spec :
    ∃ k, ∃ t : Term (Fin p.code.N) (Fin k),
      t.Presents d (target d p) ∧ discover L e d p = source t := by
  cases h : test L e p with
  | true =>
    rw [success L e d p h]
    exact ⟨_,Parts.assemble_spec d p⟩
  | false =>
    obtain ⟨t,a,b,eq,_⟩ := Band.discover_spec p
    refine ⟨_,t,?_,(fallback L e d p h).trans eq⟩
    cases d
    · exact b
    · exact a

theorem palette_eq :
    (discover L e d p).1 = bif test L e p then width d p else Band.palette p := by
  cases h : test L e p with
  | true =>
    obtain ⟨t,_,eq⟩ := Parts.assemble_spec d p
    rw [success L e d p h,eq] <;> rfl
  | false =>
    obtain ⟨t,_,_,eq,_⟩ := Band.discover_spec p
    rw [fallback L e d p h,eq] <;> rfl

theorem exact_of_test (h : test L e p = true) : (discover L e d p).1 = width d p := by
  rw [palette_eq,h,Bool.cond_true]

theorem lower (four : 4 ≤ L) (h : test L e p = false) : 3 ≤ width d p := by
  by_contra bad
  have a := passes L e p ((small d p (by omega)).trans four)
  rw [h] at a
  contradiction

theorem truncated (four : 4 ≤ L) :
    min 3 (discover L e d p).1 = min 3 (width d p) := by
  rw [palette_eq]
  cases h : test L e p with
  | true => rfl
  | false =>
    have lo := lower L e d p four h
    exact (min_eq_left (lo.trans (Band.width_le p d))).trans (min_eq_left lo).symm

theorem exact_of_band (four : 4 ≤ L) (h : Band.band p ≤ 1) :
    (discover L e d p).1 = width d p := by
  rw [palette_eq]
  cases g : test L e p with
  | true => rfl
  | false =>
    have le : Band.palette p ≤ 3 := Nat.add_le_add_right h 2
    exact le_antisymm (le.trans (lower L e d p four g)) (Band.width_le p d)

def accepts (j : ℕ) := decide ((discover L e d p).1 ≤ j)

theorem accepts_iff (four : 4 ≤ L) (j : ℕ) (hj : j ≤ 2) :
    accepts L e d p j = true ↔ Admits d (target d p) j := by
  rw [accepts,decide_eq_true_eq,(Profiles.original_spec d p).2.1]
  have eq := truncated L e d p four
  omega

end HasseJump.Clique.Search.Two
