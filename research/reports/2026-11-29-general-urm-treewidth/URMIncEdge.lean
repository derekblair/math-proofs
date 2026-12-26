import URMIncSource

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Numbering Incidence URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t n m : ℕ} {td : NiceTD V} {M : Finset (Sym2 V)} {ρ : V → ℚ} {x y : V}

/-- Active introduction, including an unselected input which opens
a segment of the child. The extra occurrence keeps its own scan bit. -/
theorem edge_incidence (h : (NiceTD.introE x y td).SubtreeValid G t)
    (L : Source M ρ td) {f : V → Fin (t+1)} (fit : Program.InjectiveOnBag td.bag f)
    (u : Row (t+1) n m) (A : RowMap L u f) (φ : ℚ ↪o ℚ)
    (old : ∀ i, (data M ρ).weight (A.name i).val = scaled φ (segment u i))
    (ax : x ∈ satVerts M) (ay : y ∈ satVerts M)
    (rx : ρ x = φ (vertexRank u (f x) : ℚ)) (ry : ρ y = φ (vertexRank u (f y) : ℚ))
    (ready : Cut.Ready M td f u) {out}
    (hz : Edge.branch u (f x) (f y) (flag M s(x,y)) = some out) :
    ∃ bits v : Sym2 V → Prop, (∀ i, bits (edgeEnum h L A.name i).val ↔
        decision (Edge.pairs u (f x) (f y)) (Edge.scores u (f x) (f y) (flag M s(x,y))) i) ∧
      Replays L.g L.reduced.tree (inputsAt M td) bits v ∧ (v s(x,y) ↔ bits s(x,y)) ∧
      Mapped M ρ (.introE x y td) f v out (fun i => Cut.scale φ (vertexRank u i)) := by
  let view := edge_view h L fit u A φ old ax ay rx ry
  have align : Aligned view φ := by
    intro i
    change (data M ρ).weight (blocks (Graph.edge_names h L) A.name (singleName s(x,y)) i).val =
      scaled φ (Edge.scores u (f x) (f y) (flag M s(x,y)) i)
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m+1)).surjective i
    cases i with
    | inl i => rw [blocks_left,Edge.score_old]; exact old i
    | inr i =>
      rw [blocks_right,Subsingleton.elim i 0,Edge.score_new]
      exact edge_pin φ _ _ rx ry
  have slot (i) : view.slot (RowJoin.embed (t+1) n 0 (.inl i)) =
      fromBag (boundary M td) f i := by
    change decodeSlots (boundary M td) f (fun j => (A.priv j).val) (Fin.elim0 : Fin 0 → V)
      (RowJoin.embed (t+1) n 0 (.inl i)) = _
    rw [decodeSlots,Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  have term : (ends s(x,y)).1 ∈ boundary M td ∧ (ends s(x,y)).2 ∈ boundary M td := by
    have a : x ∈ boundary M td := mem_inter.mpr ⟨h.2.1,ax⟩
    have b : y ∈ boundary M td := mem_inter.mpr ⟨h.2.2.1,ay⟩
    rcases orientation x y with ⟨a₁,a₂⟩|⟨a₁,a₂⟩
    · rw [← a₁,← a₂]; exact ⟨a,b⟩
    · rw [← a₁,← a₂]; exact ⟨b,a⟩
  have dis : Disjoint (inputsAt M td) ({s(x,y)} : Set (Sym2 V)) := by
    apply Set.disjoint_left.mpr
    intro i hi he
    exact h.2.2.2.1 ((Set.mem_singleton_iff.mp he) ▸ hi.1)
  have active : Edge.Active u (f x) (f y) :=
    ⟨(ready.active _ h.2.1).mpr ax,(ready.active _ h.2.2.1).mpr ay⟩
  have pass := (Edge.active_iff u (f x) (f y) (flag M s(x,y)) active).mp
    (by rw [hz] <;> rfl)
  rw [Edge.branch,if_pos active,if_pos pass.1] at hz
  obtain ⟨v,run,safe,lift,s,copy,left,right⟩ :=
    lift_extra (q := ends) L.reduced.trace L.run dis
      (by intro i hi; rw [Set.mem_singleton_iff.mp hi]; exact term)
      (fun i _ => congrFun L.pairs.symm i) L.safe view align pass.2
  have union : inputsAt M (.introE x y td) = inputsAt M td ∪ {s(x,y)} := by
    rw [show inputsAt M (.introE x y td) = insert s(x,y) (inputsAt M td) by
      simp only [inputsAt,NiceTD.introEdges,coe_insert,Graph.live]
      exact Piece.activeEdge ends _ _ _ ⟨(mem_inter.mp term.1).2,(mem_inter.mp term.2).2⟩]
    ext i
    simp [or_comm]
  rw [← union] at run safe
  have result := map_scan h fit (ready_slots ready) (RowJoin.onBag 0 (vertexRank u))
    (RowJoin.terminals n 0 u.1) run safe view slot lift hz
  refine ⟨s,v,copy,left,right _ (Set.mem_singleton _),?_⟩
  simpa only [RowJoin.onBag,Equiv.symm_apply_apply,Sum.elim] using result

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.edge_incidence
