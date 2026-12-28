import MathProofs.DyadicRank.PairAlphabet
import MathProofs.DyadicRank.FromLists
import Mathlib.Data.Fintype.Pi

/-! Assign a subset of the roles to one interval. The fixed value
outside the subset makes the representation unique. It plays no part
in any edge test, collision test or monomial. -/
noncomputable section
namespace DyadicRank.MomentShore
open Finset
open scoped Classical
variable {I V R : Type} [DecidableEq I] [DecidableEq V]

structure Fits (v : V) (N : V → List V) (E : I → I → Prop)
    (s : Finset V) (A : Finset I) (M : I → V → Prop) (f : I → V) : Prop where
  idle : ∀ i, i ∉ A → f i = v
  site : ∀ i ∈ A, f i ∈ s
  test : ∀ i ∈ A, M i (f i)
  unique : ∀ i ∈ A, ∀ j ∈ A, f i = f j → i = j
  arc : ∀ i ∈ A, ∀ j ∈ A, E i j → f j ∈ N (f i)

def trim (v : V) (B : Finset I) (f : I → V) (i : I) :=
  if i ∈ B then f i else v

def splice (B : Finset I) (f g : I → V) (i : I) :=
  if i ∈ B then f i else g i

def side (A : Finset I) (s : Finset V) (f : I → V) :=
  A.filter fun i => f i ∈ s

/-- The opposite shore needs no report if it receives no roles. -/
def tint (N : V → List V) (t : Finset V) (C : Finset I) (x : V) : Finset V :=
  if C = ∅ then ∅ else (N x).toFinset ∩ t

def report (N : V → List V) (s t : Finset V) (B C : Finset I)
    (f : I → V) (i : I) : Finset V :=
  if i ∈ B then tint N t C (f i) else if i ∈ C then tint N s B (f i) else ∅

/-- Own the outgoing signature, check all incoming requirements. -/
def child (N : V → List V) (E : I → I → Prop) (M : I → V → Prop)
    (t : Finset V) (C : Finset I) (u : I → Finset V) (i : I) (x : V) :=
  M i x ∧ tint N t C x = u i ∧ ∀ j ∈ C, E j i → x ∈ u j

theorem partition {A B : Finset I} (hb : B ⊆ A) :
    B ∪ (A \ B) = A ∧ Disjoint B (A \ B) := by
  constructor
  · ext i
    simp only [mem_union,mem_sdiff]
    by_cases h : i ∈ B
    · exact iff_of_true (Or.inl h) (hb h)
    · simp [h]
  · exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h

variable [Fintype I] [Fintype V]

def placements (v : V) (N : V → List V) (E : I → I → Prop)
    (s : Finset V) (A : Finset I) (M : I → V → Prop) :=
  univ.filter fun f => Fits v N E s A M f

omit [DecidableEq V] in
theorem mem_placements (v : V) (N : V → List V) (E : I → I → Prop)
    (s : Finset V) (A : Finset I) (M : I → V → Prop) (f : I → V) :
    f ∈ placements v N E s A M ↔ Fits v N E s A M f := by
  simp only [placements,mem_filter,mem_univ,true_and]

def mass [CommRing R] (z : I × V → R) (v : V) (N : V → List V) (E : I → I → Prop)
    (s : Finset V) (A : Finset I) (M : I → V → Prop) :=
  ∑ f ∈ placements v N E s A M, ∏ i ∈ A, z (i,f i)

end DyadicRank.MomentShore
