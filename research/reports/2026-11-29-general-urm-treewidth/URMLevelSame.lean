import URMLevelMix

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
variable {V : Type} [LinearOrder V]
abbrev Ranks (V : Type) := V → ℚ

def Same (A : Finset V) (p q : Ranks V) :=
  ∀ i ∈ A, ∀ j ∈ A, p i ≤ p j ↔ q i ≤ q j

variable {A B U : Finset V} {p q r : Ranks V}

theorem Same.refl (A : Finset V) (p : Ranks V) : Same A p p := fun _ _ _ _ => Iff.rfl

theorem Same.symm (a : Same A p q) : Same A q p := fun x hx y hy => (a x hx y hy).symm

theorem Same.trans (a : Same A p q) (b : Same A q r) : Same A p r :=
  fun x hx y hy => (a x hx y hy).trans (b x hx y hy)

theorem Same.sub (a : Same U p q) (h : A ⊆ U) : Same A p q :=
  fun x hx y hy => a x (h hx) y (h hy)

theorem same_move (f : ℚ ↪o ℚ) (eq : ∀ x ∈ A, f (p x) = q x) : Same A p q := by
  intro x hx y hy
  rw [← eq x hx,← eq y hy,f.le_iff_le]

theorem Same.move (a : Same A p q) : ∃ f : ℚ ↪o ℚ, ∀ x ∈ A, f (p x) = q x := by
  obtain ⟨f,eq⟩ := Piece.align (fun i : ↥A => p i.val) (fun i => q i.val)
    (fun i j => a _ i.property _ j.property)
  exact ⟨f,fun x hx => eq ⟨x,hx⟩⟩

theorem moved_image (f : ℚ ↪o ℚ) (eq : ∀ x ∈ A, f (p x) = q x) :
    (A.image p).image f = A.image q := by
  rw [image_image]
  exact image_congr eq

def splitAt (A B : Finset V) (p : Ranks V) := route (A.image p) (B.image p)

theorem Same.split (s : Same U p q) (a : A ⊆ U) (b : B ⊆ U) :
    splitAt A B p = splitAt A B q := by
  obtain ⟨f,eq⟩ := s.move
  unfold splitAt
  rw [← route_image _ _ f.strictMono,
    moved_image f (p := p) (q := q) (fun x hx => eq x (a hx)),
    moved_image f (p := p) (q := q) (fun x hx => eq x (b hx))]

theorem Same.pin (s : Same A p q) (f : ℚ ↪o ℚ)
    (eq : (A.image p).image f = A.image q) : ∀ x ∈ A, f (p x) = q x := by
  obtain ⟨g,h⟩ := s.move
  have fixed := fixed_image f g (eq.trans (moved_image g h).symm)
  exact fun x hx => (fixed _ (mem_image_of_mem _ hx)).trans (h _ hx)

/-- The children keep their vertex labels. A single full path
therefore determines all cross comparisons, including hidden ties. -/
theorem same_union (a : Same A p q) (b : Same B p q)
    (shape : splitAt A B p = splitAt A B q) : Same (A ∪ B) p q := by
  obtain ⟨f,l,r⟩ := route_align shape
  exact same_move f fun x hx => (mem_union.mp hx).elim (a.pin f l x) (b.pin f r x)

theorem patch (A B : Finset V) (p q : Ranks V) (f g : ℚ ↪o ℚ)
    (eq : ∀ i ∈ A, i ∈ B → f (p i) = g (q i)) :
    ∃ r : Ranks V, (∀ i ∈ A, f (p i) = r i) ∧ (∀ i ∈ B, g (q i) = r i) := by
  refine ⟨fun i => if i ∈ A then f (p i) else g (q i),fun i hi => (if_pos hi).symm,?_⟩
  intro i hi
  by_cases h : i ∈ A
  · exact (eq i h hi).symm.trans (if_pos h).symm
  · exact (if_neg h).symm

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.Same.refl
#print axioms URMForestLift.Reduction.Cut.Census.Same.symm
#print axioms URMForestLift.Reduction.Cut.Census.Same.trans
#print axioms URMForestLift.Reduction.Cut.Census.Same.sub
#print axioms URMForestLift.Reduction.Cut.Census.same_move
#print axioms URMForestLift.Reduction.Cut.Census.Same.move
#print axioms URMForestLift.Reduction.Cut.Census.moved_image
#print axioms URMForestLift.Reduction.Cut.Census.Same.split
#print axioms URMForestLift.Reduction.Cut.Census.Same.pin
#print axioms URMForestLift.Reduction.Cut.Census.same_union
#print axioms URMForestLift.Reduction.Cut.Census.patch
