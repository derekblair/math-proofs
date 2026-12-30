import URMRowNames

namespace URMForestLift.Reduction.Graph
open Finset URMTreewidth Numbering Summary.Bits
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t n k m j : ℕ} {td l d : NiceTD V} {M : Finset (Sym2 V)} {ρ : V → ℚ}

/-- The child topology in its own row, before a join or edge instruction.
No rank assignment, output trace or data of a sibling occur in this map. -/
structure RowMap (L : Source M ρ td) (x : Row (t+1) n m) (f : V → Fin (t+1)) where
  priv : Fin n ≃ ↥L.privateSet
  name : Fin m ≃ ↥L.reduced.tree.edges
  incidence : ∀ i, let read := inRow (boundary M td) f (fun a => (priv a).val);
    Same ((x.2.2.1 i).map read read) ((L.reduced.tree.ends (name i).val).map some some)

/-- Build the joint presentation from two separate child maps and
their exposed scores on the same rational scale. -/
def join_view (h : (NiceTD.join l d).SubtreeValid G t)
    (L : Source M ρ l) (R : Source M ρ d) {f : V → Fin (t+1)}
    (fit : Program.InjectiveOnBag l.bag f)
    (x : Row (t+1) n m) (y : Row (t+1) k j) (code : ↥(RowJoin.orders x y))
    (A : RowMap L x f) (D : RowMap R y f) (φ : ℚ ↪o ℚ)
    (ls : ∀ i, (data M ρ).weight (A.name i).val =
      toLex (φ ((code.val (.inr (.inl i))).val : ℚ),!x.2.2.2.1 i))
    (rs : ∀ i, (data M ρ).weight (D.name i).val =
      toLex (φ ((code.val (.inr (.inr i))).val : ℚ),!y.2.2.2.1 i)) :
    Presentation (RowJoin.ends x y) (RowJoin.weights x y code)
      (splice L.reduced.tree R.reduced.tree.ends) (data M ρ).weight
      (↑L.reduced.tree.edges ∪ ↑R.reduced.tree.edges) := by
  let u := fun i => (A.priv i).val
  let v := fun i => (D.priv i).val
  refine present (join_names h L R) A.name D.name (decodeSlots (boundary M l) f u v)
    (join_slots h L R fit A.priv D.priv) φ _ _ _ _ ?_ ?_
  · intro i
    try dsimp only
    rw [RowJoin.weight_pin,splice,if_pos (A.name i).property]
    refine ⟨?_,ls i⟩
    have read := A.incidence i
    try dsimp only at read
    rw [← left_pair (boundary M l) f u v (x.2.2.1 i)] at read
    simp only [RowJoin.ends,Equiv.symm_apply_apply]
    exact read
  · intro i
    have miss : (D.name i).val ∉ L.reduced.tree.edges := fun hit =>
      Set.disjoint_left.mp (join_names h L R) hit (D.name i).property
    try dsimp only
    rw [RowJoin.weight_pin,splice,if_neg miss]
    refine ⟨?_,rs i⟩
    have read := D.incidence i
    try dsimp only at read
    rw [show inRow (boundary M d) f v = inRow (boundary M l) f v by simp only [boundary,h.1],
      ← right_pair (boundary M l) f u v (y.2.2.1 i)] at read
    simp only [RowJoin.ends,Equiv.symm_apply_apply]
    exact read

theorem join_readback (h : (NiceTD.join l d).SubtreeValid G t)
    (L : Source M ρ l) (R : Source M ρ d) {f : V → Fin (t+1)}
    (fit : Program.InjectiveOnBag l.bag f)
    (x : Row (t+1) n m) (y : Row (t+1) k j) (code : ↥(RowJoin.orders x y))
    (A : RowMap L x f) (D : RowMap R y f) (φ : ℚ ↪o ℚ)
    (ls : ∀ i, (data M ρ).weight (A.name i).val =
      toLex (φ ((code.val (.inr (.inl i))).val : ℚ),!x.2.2.2.1 i))
    (rs : ∀ i, (data M ρ).weight (D.name i).val =
      toLex (φ ((code.val (.inr (.inr i))).val : ℚ),!y.2.2.2.1 i)) :
    ∃ s, On ends (data M ρ).weight (inputsAt M (.join l d)) s ∧
      (∀ i, s (joinEnum h L R A.name D.name i).val ↔
        decision (RowJoin.ends x y) (RowJoin.weights x y code) i) ∧
      ((RowJoin.combine x y code).isSome = true ↔
        Preserved (data M ρ).weight (inputsAt M (.join l d)) s) :=
  join_original h L R x y code (join_view h L R fit x y code A D φ ls rs)

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.join_readback
