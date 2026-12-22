import Mathlib

namespace TreedepthPosetHeight

/-- A numeric topological labelling bounded by H certifies height H+1
for the generated reachability order, not just for original arcs. -/
theorem height_of_bounded_rank {V : Type*} (arcs : V → V → Prop)
    (rank : V → ℕ) (H : ℕ)
    (lt : ∀ {a b}, arcs a b → rank a < rank b)
    (bound : ∀ a, rank a ≤ H)
    {m : ℕ} (word : Fin m → V)
    (chain : ∀ ⦃i j : Fin m⦄, i < j → Relation.TransGen arcs (word i) (word j)) :
    m ≤ H+1 := by
  have htrans {a b} (h : Relation.TransGen arcs a b) : rank a < rank b := by
    induction h with
    | single h => exact lt h
    | tail _ h ih => exact ih.trans (lt h)
  let f (i : Fin m) : Fin (H+1) := ⟨rank (word i), by
    have := bound (word i)
    omega⟩
  have hf : StrictMono f := fun a b h => htrans (chain h)
  simpa using Fintype.card_le_of_injective f hf.injective

#print axioms height_of_bounded_rank
end TreedepthPosetHeight
