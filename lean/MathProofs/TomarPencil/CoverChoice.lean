import MathProofs.TomarPencil.CoverData

/-! A solution to the fifth-column test gives nine indexed parts.
For each target we request either a repeated fifth symbol or a free
spread containing two of its members. For a nine-row target the free
spread must also contain a row outside the target. -/
namespace TomarPencil.Uniform.Cover
open Finset
open TomarPencil.Mixed

def Twin (A D : Bag) : Prop := ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ i ∈ D ∧ j ∈ D

def Request (B : Board) (D : Bag) : Prop :=
  (D.card = 2 ∨ (D.card = 9 ∧ ∀ i ∈ D, i < 81)) ∧ (∀ i ∈ D, i < 129) ∧
  ∀ i ∈ D, ∀ j ∈ D, i ≠ j → B.S.foot i &&& B.S.foot j = 0

structure Choice (B : Board) where
  fiber : Cell → Bag
  nine : ∀ e, (fiber e).card = 9
  exact : ∀ e, B.T.Exact (fiber e)
  unique : ∀ i < 81, ∃! e, i ∈ fiber e
  force : ∀ D, Request B D → (∃ e, Twin (fiber e) D) ∨
    ∃ A, B.S.Exact A ∧ A.card = 10 ∧ (∀ e, ¬ Twin (fiber e) A) ∧ Twin A D ∧
      (D.card = 9 → ∃ x ∈ A, x < 81 ∧ x ∉ D)

structure Catalog where
  B : Board
  trans : Index
  free : Index
  codes : Word

def Catalog.X (C : Catalog) := parts C.trans C.codes

structure Sound (C : Catalog) : Prop where
  trans : Lists C.B.T C.trans 9
  free : Lists C.B.S C.free 10
  verified : C.X.Valid

namespace Catalog
variable {C : Catalog} {P : Choice C.B} {j : ℕ}

def Represents (C : Catalog) (j : ℕ) (A : Bag) := j < C.trans.width ∧
  ∀ i < 81, (C.trans.atRow i).testBit j = true ↔ i ∈ A

theorem represents_iff (c : Sound C) {A : Bag} (r : C.Represents j A)
    (s : ∀ i ∈ A, i < 81) (i) : i ∈ C.X.row j ↔ i ∈ A := by
  constructor
  · intro a
    have k := c.verified.1 _ r.1 _ a
    exact (r.2 _ k).mp ((c.verified.2 _ r.1 _ k).mpr a)
  intro a
  exact (c.verified.2 _ r.1 _ (s _ a)).mp ((r.2 _ (s _ a)).mpr a)

structure Assignment {C : Catalog} (P : Choice C.B) where
  idx : Cell → ℕ
  correct : ∀ e, C.Represents (idx e) (P.fiber e)

theorem assign (c : Sound C) (P : Choice C.B) : Nonempty (Assignment (C := C) P) := by
  choose f b h using fun e => c.trans _ (P.exact e) (P.nine e)
  exact ⟨f,fun e => ⟨b e,h e⟩⟩

namespace Assignment
variable (g : Assignment (C := C) P)

def chosen := univ.image g.idx

theorem members (c : Sound C) (e : Cell) (i : ℕ) :
    i ∈ C.X.row (g.idx e) ↔ i ∈ P.fiber e :=
  represents_iff c (g.correct e) (P.exact e).1 i

theorem injective (c : Sound C) : Function.Injective g.idx := by
  intro a b t
  obtain ⟨x,h⟩ := card_pos.mp (show 0 < (P.fiber a).card by rw [P.nine]; decide)
  have v := (g.members c a x).mpr h
  rw [t] at v
  exact (P.unique x ((P.exact a).1 x h)).unique h ((g.members c b x).mp v)

theorem size (c : Sound C) : g.chosen.card = 9 := by
  rw [chosen,card_image_of_injective _ (g.injective c)]; decide

theorem cover (c : Sound C) : C.X.Exact g.chosen := by
  constructor
  · intro j a
    obtain ⟨e,_,rfl⟩ := mem_image.mp a
    exact (g.correct e).1
  intro i k
  obtain ⟨e,h,u⟩ := P.unique i k
  refine ⟨g.idx e,⟨mem_image_of_mem _ (mem_univ _),(g.members c e i).mpr h⟩,?_⟩
  rintro j ⟨a,b⟩
  obtain ⟨z,_,rfl⟩ := mem_image.mp a
  exact congrArg g.idx (u _ ((g.members c z i).mp b))

theorem nodup (c : Sound C) (e : Cell) : (C.X.row (g.idx e)).Nodup := by
  have eq : (C.X.row (g.idx e)).toFinset = P.fiber e := by
    ext; rw [List.mem_toFinset,g.members c]
  change Multiset.Nodup (C.X.row (g.idx e) : Multiset ℕ)
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (C.X.row (g.idx e)).toFinset.card = (C.X.row (g.idx e)).length
  rw [eq,P.nine]
  rfl

end Assignment
end Catalog
end TomarPencil.Uniform.Cover
