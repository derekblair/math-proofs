import URMOutput

namespace URMForestLift.Reduction.Summary.Bits.RowJoin
open Finset

variable {b n k m j : ℕ}

/-- Consecutive blocks for bag, left-private and right-private vertices.
The analogous two blocks for occurrences keep parallel edges separate. -/
abbrev V (b n k : ℕ) := Fin (b + (n + k))

def embed (b n k : ℕ) : Fin b ⊕ (Fin n ⊕ Fin k) ≃ V b n k :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

def bag (b n k : ℕ) := univ.image (fun x => embed b n k (.inl x))

theorem bag_card (b n k : ℕ) : (bag b n k).card = b := by
  have inj : Function.Injective (fun x => embed b n k (.inl x)) := by
    intro x y h
    exact Sum.inl.inj ((embed b n k).injective h)
  rw [bag,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

def onBag {T : Type} (d : T) (f : Fin b → T) (x : V b n k) : T :=
  Sum.elim f (fun _ => d) ((embed b n k).symm x)

def terminals (n k : ℕ) (a : Fin b → Bool) : Finset (V b n k) :=
  (bag b n k).filter fun x => onBag false a x = true

theorem terminals_mem (a : Fin b → Bool) (i : Fin b) :
    embed b n k (.inl i) ∈ terminals n k a ↔ a i = true := by
  rw [terminals,mem_filter]
  have h : embed b n k (.inl i) ∈ bag b n k :=
    mem_image.mpr ⟨i,mem_univ _,rfl⟩
  simp [h,onBag]

variable (s : Row b n m) (t : Row b k j)

def ends (e : Fin (m+j)) : V b n k × V b n k :=
  let l : Vertex b n → V b n k := fun x => embed b n k (x.map id Sum.inl)
  let r : Vertex b k → V b n k := fun x => embed b n k (x.map id Sum.inr)
  Sum.elim (fun i => Prod.map l l (s.2.2.1 i)) (fun i => Prod.map r r (t.2.2.1 i))
    (finSumFinEquiv.symm e)

def orders := joinCells s.1 (decode s) (decode t)

def flag : Fin m ⊕ Fin j → Bool := Sum.elim (decode s).selected (decode t).selected

variable (c : ↥(orders s t))

theorem order_spec :
    Compatible s.1 (decode s) (decode t) ∧ indexRank c.val = c.val ∧
      Respects s.1 (decode s) Sum.inl c.val ∧ Respects s.1 (decode t) Sum.inr c.val :=
  joinCells_spec s.1 (decode s) (decode t) c.property

def weights (e : Fin (m+j)) : ℕ ×ₗ Bool :=
  let i := finSumFinEquiv.symm e
  toLex ((c.val (.inr i)).val,!(flag s t i))

def rank (x : V b n k) : ℕ :=
  onBag 0 (fun i => if h : s.1 i = true then (c.val (.inl ⟨i,h⟩)).val else 0) x

theorem rank_pin (i : Fin b) (hi : s.1 i = true) :
    rank s t c (embed b n k (.inl i)) = (c.val (.inl ⟨i,hi⟩)).val := by
  simp [rank,onBag,hi]

theorem weight_pin (i : Fin m ⊕ Fin j) :
    weights s t c (finSumFinEquiv i) =
      toLex ((c.val (.inr i)).val,!(flag s t i)) := by
  simp [weights]

/-- A branch is indexed by the code, not by its result. Equal output rows
from different codes must be accumulated with multiplicity. -/
def branch : Option (Output.Entry (bag b n k).card) :=
  Output.emit (bag b n k) (terminals n k s.1) (ends s t) (weights s t c)
    (terminals n k s.1) univ univ (onBag false (unionCover (decode s) (decode t)))
    (rank s t c) (subset_univ _) (by intro i _; exact ⟨mem_univ _,mem_univ _⟩)

theorem branch_iff :
    (branch s t c).isSome = true ↔
      ∀ i : Fin m ⊕ Fin j, flag s t i = true →
        finSumFinEquiv i ∈ accepted (ends s t) (weights s t c)
          (fun e => e ∈ (univ : Finset (Fin (m+j)))) := by
  unfold branch
  rw [Output.emit_iff]
  constructor
  · intro ok i hi
    exact ok _ (mem_univ _) (by simp [weight_pin,hi])
  · intro ok e _ he
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective e
    exact ok i (by simpa [weight_pin] using he)

theorem branch_align (r : Pins s.1 (Fin m) → ℚ) (u : Pins s.1 (Fin j) → ℚ)
    (l : Records s.1 (decode s) r) (h : Records s.1 (decode t) u) :
    Compatible s.1 (decode s) (decode t) ∧ ∃ (f g : ℚ ↪o ℚ),
      (∀ i, f (r i) = ((c.val (expose s.1 Sum.inl i)).val : ℚ)) ∧
      (∀ i, g (u i) = ((c.val (expose s.1 Sum.inr i)).val : ℚ)) :=
  join_align s.1 (decode s) (decode t) r u l h c.property

end URMForestLift.Reduction.Summary.Bits.RowJoin
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.bag_card
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.terminals_mem
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.order_spec
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.rank_pin
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.weight_pin
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.branch_iff
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.branch_align
