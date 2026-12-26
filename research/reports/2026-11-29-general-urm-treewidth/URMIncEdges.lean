import URMIncVertices

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Summary.Bits.Program Numbering URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {ρ σ : V → ℚ} {u v : V}
    {w : Sym2 V → ℤ} {p q : Bundle (t+1)}
variable {n m : ℕ} {x : Row (t+1) n m} {z : Output.Entry (t+1)}

/-- The inactive branch still canonicalizes its result. Transport that
permutation while leaving the old full support and trace untouched. -/
theorem skip_incidence (h : (NiceTD.introE u v td).SubtreeValid G t)
    (a : Named M ρ td f x) (ready : Cut.Ready M td f x)
    (off : ¬ Edge.Active x (f u) (f v))
    (pass : Edge.branch x (f u) (f v) (flag M s(u,v)) = some z) :
    Mapped M ρ (.introE u v td) f (fun e => e ∈ a.src.g.edges) z
      (fun i => Cut.scale a.scale (vertexRank x i)) := by
  have no : ¬ (u ∈ satVerts M ∧ v ∈ satVerts M) := fun hit =>
    off ⟨(ready.active _ h.2.1).mpr hit.1,(ready.active _ h.2.2.1).mpr hit.2⟩
  have miss : ¬ ((ends s(u,v)).1 ∈ satVerts M ∧ (ends s(u,v)).2 ∈ satVerts M) := by
    rcases orientation u v with ⟨l,r⟩|⟨l,r⟩
    · rw [← l,← r]; exact no
    · rw [← l,← r]; exact mt And.symm no
  have noEdge : s(u,v) ∉ M := fun he => miss (saturated he)
  have inputs : inputsAt M (.introE u v td) = inputsAt M td := by
    ext e
    change (e ∈ insert s(u,v) td.introEdges ∧ _) ↔ (e ∈ td.introEdges ∧ _)
    rw [mem_insert]
    exact ⟨fun ⟨he,hx⟩ => ⟨he.resolve_left (fun eq => miss (eq ▸ hx)),hx⟩,
      fun ⟨he,hx⟩ => ⟨.inr he,hx⟩⟩
  simp only [Edge.inactive _ _ _ _ off,flag,decide_eq_true_eq,if_neg noEdge] at pass
  cases pass
  let L := a.src
  let R : Source M ρ (.introE u v td) := ⟨L.g,L.vertices,L.pairs,
    by rw [inputs]; exact L.run,by rw [inputs]; exact L.safe,L.reduced⟩
  have raw : Incidence.Displays x a.scale (fromBag (boundary M td) f)
      L.reduced.tree (boundary M td) some (data M ρ).weight :=
    ⟨a.names.priv,a.names.name,fun i => ⟨a.names.incidence i,(a.weights i).symm⟩⟩
  obtain ⟨ψ,⟨b,e,ok⟩,pins⟩ := raw.canon
  exact ⟨R,fun _ => Iff.rfl,⟨b,e,fun i => (ok i).1⟩,ψ,fun i => (ok i).2.symm,pins⟩

theorem edge_paired (h : (NiceTD.introE u v td).SubtreeValid G t)
    (a : Named M ρ td f x) (ready : Cut.Ready M td f x)
    (pass : Edge.branch x (f u) (f v) (flag M s(u,v)) = some z) :
    ∀ i j, s(i,j) ∈ (NiceTD.introE u v td).introEdges → s(i,j) ∈ M → ρ i = ρ j := by
  intro i j he hm
  rcases mem_insert.mp he with eq|old
  · have chosen : s(u,v) ∈ M := eq ▸ hm
    have l : u ∈ boundary M td := mem_inter.mpr ⟨h.2.1,mem_satVerts.mpr ⟨_,chosen,by simp⟩⟩
    have r : v ∈ boundary M td := mem_inter.mpr ⟨h.2.2.1,mem_satVerts.mpr ⟨_,chosen,by simp⟩⟩
    have act : Edge.Active x (f u) (f v) := ⟨ready.hit ⟨u,l⟩,ready.hit ⟨v,r⟩⟩
    have ok := (Edge.active_iff x (f u) (f v) (flag M s(u,v)) act).mp (by rw [pass] <;> rfl)
    have pins := (ok.1 (decide_eq_true chosen)).2.2
    have agree := (a.ranks u l).symm.trans
      ((congrArg (Cut.scale a.scale) pins).trans (a.ranks v r))
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact agree
    · exact agree.symm
  · exact a.paired _ _ old hm

theorem linked_edge (h : (NiceTD.introE u v td).SubtreeValid G t)
    (fit : InjectiveOnBag td.bag f) (ready : Cut.Ready M td f p.state.2.2)
    (a : Named M ρ td f p.state.2.2) (below : Lineage G t M w ρ td f p a.src.g.edges)
    (step : q ∈ Bundle.insertEdge (f u) (f v) (flag M s(u,v)) (flag M s(u,v)) (w s(u,v)) p)
    (after : Cut.Ready M (.introE u v td) f q.state.2.2) :
    Linked G M w ρ (.introE u v td) f q := by
  obtain ⟨z,pass,eq⟩ := Cut.offer_state _ _ _ _ step
  have paired := edge_paired h a ready pass
  by_cases act : Edge.Active p.state.2.2 (f u) (f v)
  · have l := (ready.active _ h.2.1).mp act.1
    have r := (ready.active _ h.2.2.1).mp act.2
    obtain ⟨bits,s,copy,play,fresh,out⟩ := edge_incidence h a.src fit p.state.2.2 a.names
      a.scale a.weights l r (a.ranks _ (mem_inter.mpr ⟨h.2.1,l⟩)).symm
      (a.ranks _ (mem_inter.mpr ⟨h.2.2.1,r⟩)).symm ready pass
    obtain ⟨b,mem⟩ := named_output (p := q) eq out after a.ranks paired
    exact ⟨b,.edge a below h act step pass eq bits copy
      (fun i hi => (mem i).trans (play i hi)) ((mem _).trans fresh)⟩
  · have out := skip_incidence h a ready act pass
    obtain ⟨b,mem⟩ := named_output (p := q) eq out after a.ranks paired
    have same : b.src.g.edges = a.src.g.edges := Finset.ext mem
    refine ⟨b,?_⟩
    rw [same]
    exact .skip a below act step

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.skip_incidence
#print axioms URMForestLift.Reduction.Graph.edge_paired
#print axioms URMForestLift.Reduction.Graph.linked_edge
