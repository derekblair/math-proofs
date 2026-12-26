import URMCutSingle

namespace URMForestLift.Reduction.Cut
open Summary.Bits URMTreewidth Finset
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t m n : ℕ} {td : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {x : Row (t+1) n m} {u v : V} {ρ : V → ℚ} {φ : ℚ ↪o ℚ}

theorem edge_step (h : (NiceTD.introE u v td).SubtreeValid G t)
    (fit : Program.InjectiveOnBag td.bag f) (L : Ready M td f x) (a : Rep M td f x ρ φ)
    (act : Edge.Active x (f u) (f v)) :
    let take := Graph.flag M s(u,v)
    ((Edge.branch x (f u) (f v) take).isSome = true ↔
      Edge.Permitted x (f u) (f v) take ∧ Safe (original M ρ (.introE u v td))) ∧
    ∀ z, Edge.branch x (f u) (f v) take = some z →
      ∃ ψ, Rep M (.introE u v td) f (canonical z.2.2.1) ρ ψ ∧
        readRanks (canonical z.2.2.1) ψ =
          (Edge.remaining x (f u) (f v) take).image (scale φ) := by
  intro take
  have hu : u ∈ Graph.boundary M td := mem_inter.mpr ⟨h.2.1,(L.active _ h.2.1).mp act.1⟩
  have hv : v ∈ Graph.boundary M td := mem_inter.mpr ⟨h.2.2.1,(L.active _ h.2.2.1).mp act.2⟩
  obtain ⟨good,view⟩ := edge_glue h fit L a hu hv
  have test : (Edge.branch x (f u) (f v) take).isSome = true ↔
      Edge.Permitted x (f u) (f v) take ∧ Safe (original M ρ (.introE u v td)) := by
    rw [Edge.active_iff _ _ _ _ act]
    exact and_congr Iff.rfl ((verdict _ _ φ).symm.trans good)
  refine ⟨test,?_⟩
  intro z hz
  obtain ⟨permit,safe⟩ := test.mp (by rw [hz] <;> rfl)
  have sub := (Edge.projection x (f u) (f v) take hz).subset
  rw [Edge.branch,if_pos act,if_pos permit] at hz
  let portSlots := slots M td f
  have shown := scan_shows φ portSlots x.1 (Edge.covered x (f u) (f v) take)
    (RowJoin.onBag 0 (vertexRank x)) (Edge.scores x (f u) (f v) take)
    (Edge.pairs x (f u) (f v)) (RowJoin.terminals n 0 x.1) L.hit hz
  have pin : (fun i => scale φ (RowJoin.onBag 0 (vertexRank x) (common portSlots n 0 i))) =
      fun i => ρ i.val := by
    funext i
    simpa [common,RowJoin.onBag,portSlots,slots] using a.ranks i.val i.property
  rw [pin] at shown
  have link : cuts (all (Edge.pairs x (f u) (f v))
      (Numbering.scaled φ ∘ Edge.scores x (f u) (f v) take)) (common portSlots n 0) =
      cuts (original M ρ (.introE u v td)) (fun i : ↥(Graph.boundary M td) => i.val) := view
  rw [link] at shown
  rw [Edge.remaining,if_pos act] at sub ⊢
  refine from_shows (td := .introE u v td) (f := f) (z := z) safe ?_
    (Subset.trans (image_subset_image sub) a.origin) shown
  intro i j he hm
  rcases mem_insert.mp he with eq|old
  · have yes : take = true := decide_eq_true (eq ▸ hm)
    have ranks := (permit yes).2.2
    have same := (a.ranks u hu).symm.trans ((congrArg (scale φ) ranks).trans (a.ranks v hv))
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact same
    · exact same.symm
  · exact a.paired _ _ old hm

theorem Rep.edge_values (h : (NiceTD.introE u v td).SubtreeValid G t)
    (fit : Program.InjectiveOnBag td.bag f) (L : Ready M td f x)
    (rep : Rep M td f x ρ φ) {z}
    (hz : Edge.branch x (f u) (f v) (Graph.flag M s(u,v)) = some z) :
    ∃ η, Rep M (.introE u v td) f (canonical z.2.2.1) ρ η ∧
      readRanks (canonical z.2.2.1) η =
        (Edge.remaining x (f u) (f v) (Graph.flag M s(u,v))).image (scale φ) := by
  by_cases act : Edge.Active x (f u) (f v)
  · exact (edge_step h fit L rep act).2 z hz
  have no : ¬ (u ∈ satVerts M ∧ v ∈ satVerts M) := fun hit =>
    act ⟨(L.active _ h.2.1).mpr hit.1,(L.active _ h.2.2.1).mpr hit.2⟩
  have off : s(u,v) ∉ M := fun hit => no
    ⟨mem_satVerts.mpr ⟨_,hit,by simp⟩,mem_satVerts.mpr ⟨_,hit,by simp⟩⟩
  simp only [Edge.inactive _ _ _ _ act,Graph.flag,decide_eq_true_eq,if_neg off] at hz
  cases hz
  have equal : original M ρ (.introE u v td) = original M ρ td := by
    have miss : ¬ ((Graph.ends s(u,v)).1 ∈ satVerts M ∧ (Graph.ends s(u,v)).2 ∈ satVerts M) := by
      rcases Graph.orientation u v with ⟨p,q⟩|⟨p,q⟩
      · rw [← p,← q]; exact no
      · rw [← p,← q]; exact mt And.symm no
    have unchanged : Graph.inputsAt M (.introE u v td) = Graph.inputsAt M td := by
      ext e
      change (e ∈ insert s(u,v) td.introEdges ∧ _) ↔ (e ∈ td.introEdges ∧ _)
      rw [mem_insert]
      exact ⟨fun ⟨he,hx⟩ => ⟨he.resolve_left (fun eq => miss (eq ▸ hx)),hx⟩,
        fun ⟨he,hx⟩ => ⟨.inr he,hx⟩⟩
    rw [original,original,unchanged]
  obtain ⟨η,rank,values,view⟩ := canonical_scale (B := ↥(Graph.boundary M td)) x φ
  refine ⟨η,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [equal]; exact rep.safe
  · intro i j he hm
    exact rep.paired i j ((mem_insert.mp he).resolve_left (fun eq => off (eq ▸ hm))) hm
  · intro i hi
    exact (rank _ (L.hit ⟨i,hi⟩)).trans (rep.ranks i hi)
  · rw [equal]
    exact (view _).trans rep.view
  · change readRanks (canonical x) η ⊆ _
    rw [values]
    exact rep.origin
  · rw [Edge.remaining,if_neg act]
    exact values

theorem Rep.edge (h : (NiceTD.introE u v td).SubtreeValid G t)
    (fit : Program.InjectiveOnBag td.bag f) (L : Ready M td f x)
    (rep : Rep M td f x ρ φ) {z}
    (hz : Edge.branch x (f u) (f v) (Graph.flag M s(u,v)) = some z) :
    ∃ η, Rep M (.introE u v td) f (canonical z.2.2.1) ρ η := by
  obtain ⟨η,good,_⟩ := rep.edge_values h fit L hz
  exact ⟨η,good⟩

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.edge_step
#print axioms URMForestLift.Reduction.Cut.Rep.edge_values
#print axioms URMForestLift.Reduction.Cut.Rep.edge
