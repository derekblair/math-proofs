import URMIncSource

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Numbering Incidence URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t n k m j : ℕ} {l d : NiceTD V} {M : Finset (Sym2 V)} {ρ : V → ℚ}

/-- The original forest is specified on *both* children by the
fixed replay rule. Its independently compressed incidence is precisely
the canonical output up to private and occurrence bijections. -/
theorem join_incidence (h : (NiceTD.join l d).SubtreeValid G t)
    (L : Source M ρ l) (R : Source M ρ d) {f : V → Fin (t+1)}
    (fit : Program.InjectiveOnBag l.bag f)
    (x : Row (t+1) n m) (y : Row (t+1) k j) (code : ↥(RowJoin.orders x y))
    (A : RowMap L x f) (D : RowMap R y f) (φ : ℚ ↪o ℚ)
    (ls : ∀ i, (data M ρ).weight (A.name i).val =
      toLex (φ ((code.val (.inr (.inl i))).val : ℚ),!x.2.2.2.1 i))
    (rs : ∀ i, (data M ρ).weight (D.name i).val =
      toLex (φ ((code.val (.inr (.inr i))).val : ℚ),!y.2.2.2.1 i))
    (ready : Cut.Ready M l f x) {out} (hz : RowJoin.combine x y code = some out) :
    ∃ s u : Sym2 V → Prop, (∀ i, s (joinEnum h L R A.name D.name i).val ↔
          decision (RowJoin.ends x y) (RowJoin.weights x y code) i) ∧
      Replays L.g L.reduced.tree (inputsAt M l) s u ∧
      Replays R.g R.reduced.tree (inputsAt M d) s u ∧
      Mapped M ρ (.join l d) f u out (fun i =>
        Cut.scale φ (RowJoin.rank x y code (RowJoin.embed (t+1) n k (.inl i)))) := by
  let view := join_view h L R fit x y code A D φ ls rs
  have align : Aligned view φ := by
    intro i
    change (data M ρ).weight (blocks (join_names h L R) A.name D.name i).val =
      scaled φ (RowJoin.weights x y code i)
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin j ≃ Fin (m+j)).surjective i
    rw [RowJoin.weight_pin]
    cases i with
    | inl i => rw [blocks_left]; exact ls i
    | inr i => rw [blocks_right]; exact rs i
  have slot (i) : view.slot (RowJoin.embed (t+1) n k (.inl i)) =
      fromBag (boundary M l) f i := by
    change decodeSlots (boundary M l) f (fun j => (A.priv j).val) (fun j => (D.priv j).val)
      (RowJoin.embed (t+1) n k (.inl i)) = _
    rw [decodeSlots,Function.comp_apply,Equiv.symm_apply_apply] <;> rfl
  have sep (v) (hl : v ∈ L.g.vertices) (hr : v ∈ R.g.vertices) : v ∈ boundary M l := by
    rw [L.vertices,ground,mem_inter] at hl
    rw [R.vertices,ground,mem_inter] at hr
    exact mem_inter.mpr ⟨h.2.1 (mem_inter.mpr ⟨hl.1,hr.1⟩),hl.2⟩
  have dis : Disjoint (inputsAt M l) (inputsAt M d) :=
    Set.disjoint_left.mpr (fun _ hl hr => disjoint_left.mp h.2.2.1 hl.1 hr.1)
  have inside (i) (hi : i ∈ inputsAt M d) :
      (R.g.ends i).1 ∈ R.g.vertices ∧ (R.g.ends i).2 ∈ R.g.vertices := by
    rw [R.pairs,R.vertices]
    exact inputs_inside h.2.2.2.2 i hi
  have tr : Trace (data M ρ).weight (boundary M l) R.g R.reduced.log R.reduced.tree := by
    rw [show boundary M l = boundary M d by simp only [boundary,h.1]]
    exact R.reduced.trace
  let cover := unionCover (Summary.Bits.decode x) (Summary.Bits.decode y)
  have scan : RowJoin.scanSlots x.1 cover (RowJoin.rank x y code)
      (RowJoin.weights x y code) (RowJoin.ends x y) (RowJoin.terminals n k x.1) = some out := hz
  have test := (RowJoin.scanSlots_iff ..).mp (show (RowJoin.scanSlots x.1 cover
      (RowJoin.rank x y code) (RowJoin.weights x y code) (RowJoin.ends x y)
      (RowJoin.terminals n k x.1)).isSome = true by rw [scan] <;> rfl)
  obtain ⟨u,run,safe,lift,s,copy,left,right⟩ :=
    lift_join (q := ends) L.reduced.trace tr L.run R.run dis sep inside
      (fun i _ => congrFun L.pairs.symm i) (fun i _ => congrFun R.pairs.symm i)
      L.safe R.safe view align test
  have union : inputsAt M (.join l d) = inputsAt M l ∪ inputsAt M d := by
    simp only [inputsAt,NiceTD.introEdges,coe_union,Graph.live,Piece.inducedUnion]
  rw [← union] at run safe
  exact ⟨s,u,copy,left,right,map_scan h fit (ready_slots ready) (RowJoin.rank x y code)
    (RowJoin.terminals n k x.1) run safe view slot lift scan⟩

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.join_incidence
