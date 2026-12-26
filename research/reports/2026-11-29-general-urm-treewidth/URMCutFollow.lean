import URMCutGuards

namespace URMForestLift.Reduction.Cut
open Finset Summary.Bits Summary.Bits.Program URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {p q : Bundle (t+1)}
    {u v : V} {ρ : V → ℚ} {φ ψ : ℚ ↪o ℚ}

theorem present_option {A : Type} {o : Option A} (h : o.isSome = true) :
    ∃ z, o = some z := by
  cases o with
  | none => exact (Bool.false_ne_true h).elim
  | some z => exact ⟨z,rfl⟩

theorem follow_intro (h : (NiceTD.introV u td).SubtreeValid G t)
    (fit : InjectiveOnBag (insert u td.bag) f)
    (a : Ready M td f p.state.2.2) (rep : Rep M td f p.state.2.2 ρ φ) :
    ∃ z ∈ Bundle.add (f u) p, (activity z.state (f u) = true ↔ u ∈ satVerts M) ∧
      ∃ η, Rep M (.introV u td) f z.state.2.2 ρ η := by
  have free := a.vacant h fit
  unfold Bundle.add
  simp only [free,Bool.false_eq_true,if_false]
  by_cases hit : u ∈ satVerts M
  · obtain ⟨c,θ,pin,new⟩ := intro_code p.state.2.2 φ (f u) (ρ u)
    obtain ⟨η,parent,_⟩ := rep.activate h fit a free hit c θ pin new
    have mem : c ∈ insertCodes p.state.2.2 := by
      simp only [insertCodes,enumerate,mem_sort,mem_attach]
    refine ⟨Bundle.activate (f u) p c,List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨c,mem,rfl⟩),iff_of_true ?_ hit,η,parent⟩
    change activity (key (Introduce.activate p.state.2.2 (f u) c)) (f u) = true
    rw [key_active]
    exact (Introduce.isolated _ _ _ a.clean free).1
  · exact ⟨p,List.mem_cons.mpr (.inl rfl),iff_of_false (fun bit => Bool.false_ne_true (free.symm.trans bit))
      hit,φ,rep.inactive hit⟩

theorem follow_drop {g : V → Fin (t+1)} (h : (NiceTD.forgetV u td).SubtreeValid G t)
    (fit : InjectiveOnBag td.bag g) (stay : ∀ x ∈ td.bag.erase u, g x = f x)
    (a : Ready M td g p.state.2.2) (rep : Rep M td g p.state.2.2 ρ φ)
    (cov : Covers td.bag g (M ∩ td.introEdges) p.state.2.2.2.1)
    (hm : IsMatching G M) (localEdge : ∀ y, s(u,y) ∈ M → s(u,y) ∈ td.introEdges) :
    ∃ z ∈ Bundle.drop (g u) p, ∃ η, Rep M (.forgetV u td) f z.state.2.2 ρ η := by
  have good : (Forget.branch p.state.2.2 (g u)).isSome = true := by
    apply (Forget.branch_iff _ _ a.clean.forest).mpr
    intro bit
    obtain ⟨y,hy,_⟩ := hm.exists_partner ((a.active u h.1).mp bit)
    exact (cov.at_vertex fit h.1).mpr (mem_satVerts.mpr
      ⟨_,mem_inter.mpr ⟨hy,localEdge _ hy⟩,by simp⟩)
  obtain ⟨z,hz⟩ := present_option good
  obtain ⟨η,parent,_⟩ := rep.forget a fit h.1 stay hz
  refine ⟨Bundle.shrink p (Forget.remaining p.state.2.2 (g u)) 0 0 z,?_,η,parent⟩
  exact List.mem_map.mpr ⟨z,by rw [hz] <;> simp,rfl⟩

theorem offer_mem (i j : Fin (t+1)) (take : Bool) (v : ℤ)
    {z} (hz : Edge.branch p.state.2.2 i j take = some z) :
    ∃ q ∈ Bundle.insertEdge i j take take v p, q.state = key z.2.2.1 := by
  cases take <;>
    simp only [Bundle.insertEdge,Bool.false_eq_true,if_false,if_true,List.append_nil,
      List.nil_append,Bundle.offer]
  all_goals
    exact ⟨_,List.mem_map.mpr ⟨z,by rw [hz] <;> simp,rfl⟩,rfl⟩

theorem follow_edge (h : (NiceTD.introE u v td).SubtreeValid G t)
    (fit : InjectiveOnBag td.bag f)
    (a : Ready M td f p.state.2.2) (rep : Rep M td f p.state.2.2 ρ φ)
    (cov : Covers td.bag f (M ∩ td.introEdges) p.state.2.2.2.1)
    (cert : IsRankCert G M ρ) (w : ℤ) :
    let take := Graph.flag M s(u,v)
    ∃ z ∈ Bundle.insertEdge (f u) (f v) take take w p,
      ∃ η, Rep M (.introE u v td) f z.state.2.2 ρ η := by
  intro take
  have good : (Edge.branch p.state.2.2 (f u) (f v) take).isSome = true := by
    by_cases act : Edge.Active p.state.2.2 (f u) (f v)
    · exact (edge_step h fit a rep act).1.mpr ⟨a.permitted rep h fit cov cert,cert_safe cert h⟩
    have no : take ≠ true := by
      intro hit
      have he : s(u,v) ∈ M := of_decide_eq_true hit
      exact act ⟨(a.active u h.2.1).mpr (mem_satVerts.mpr ⟨_,he,by simp⟩),
        (a.active v h.2.2.1).mpr (mem_satVerts.mpr ⟨_,he,by simp⟩)⟩
    rw [Edge.inactive _ _ _ _ act,if_neg no] <;> rfl
  obtain ⟨z,hz⟩ := present_option good
  obtain ⟨q,hq,eq⟩ := offer_mem _ _ take w (p := p) hz
  refine ⟨q,hq,?_⟩
  rw [eq]
  exact rep.edge h fit a hz

theorem follow_join (h : (NiceTD.join l r).SubtreeValid G t)
    (fit : InjectiveOnBag l.bag f)
    (a : Ready M l f p.state.2.2) (left : Rep M l f p.state.2.2 ρ φ)
    (d : Ready M r f q.state.2.2) (right : Rep M r f q.state.2.2 ρ ψ)
    (lc : Covers l.bag f (M ∩ l.introEdges) p.state.2.2.2.1)
    (rc : Covers r.bag f (M ∩ r.introEdges) q.state.2.2.2.1)
    (cert : IsRankCert G M ρ) :
    ∃ z ∈ Bundle.merge p q, ∃ η, Rep M (.join l r) f z.state.2.2 ρ η := by
  have ok := a.compatible d h fit lc rc cert.1
  have same (i) (hi : p.state.2.2.1 i = true) :
      scale φ (vertexRank p.state.2.2 i) = scale ψ (vertexRank q.state.2.2 i) := by
    obtain ⟨v,rfl⟩ := a.cover _ hi
    have other : v.val ∈ Graph.boundary M r := by
      rw [Graph.boundary,← h.1]
      exact v.property
    exact (left.ranks _ v.property).trans (right.ranks _ other).symm
  obtain ⟨c,θ,A,D⟩ := join_code p.state.2.2 q.state.2.2 φ ψ ok same
  obtain ⟨test,step⟩ := join_step h a d left right c θ A D
  obtain ⟨z,hz⟩ := present_option (test.mpr (cert_safe cert h))
  obtain ⟨η,parent,_⟩ := step z hz
  have mem : c ∈ joinCodes p.state.2.2 q.state.2.2 := by
    simp only [joinCodes,enumerate,mem_sort,mem_attach]
  refine ⟨Bundle.combine p q c z,?_,η,parent⟩
  exact List.mem_filterMap.mpr ⟨c,mem,Option.map_eq_some_iff.mpr ⟨z,hz,rfl⟩⟩

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.present_option
#print axioms URMForestLift.Reduction.Cut.follow_intro
#print axioms URMForestLift.Reduction.Cut.follow_drop
#print axioms URMForestLift.Reduction.Cut.offer_mem
#print axioms URMForestLift.Reduction.Cut.follow_edge
#print axioms URMForestLift.Reduction.Cut.follow_join
