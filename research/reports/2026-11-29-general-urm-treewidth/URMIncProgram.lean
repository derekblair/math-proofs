import URMIncEdges
import URMIncMerge

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Summary.Bits.Program Numbering URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {ρ σ : V → ℚ} {u v : V}
    {w : Sym2 V → ℤ} {p q : Bundle (t+1)}

theorem insert_linked (h : (NiceTD.introV u td).SubtreeValid G t)
    (fit : InjectiveOnBag (insert u td.bag) f) (ready : Cut.Ready M td f p.state.2.2)
    (A : Linked G M w ρ td f p)
    (add : q ∈ Bundle.add (f u) p) (act : activity q.state (f u) = true ↔ u ∈ satVerts M) :
    ∃ σ, Linked G M w σ (.introV u td) f q := by
  obtain ⟨a,below⟩ := A
  have free := ready.vacant h fit
  simp only [Bundle.add,free,Bool.false_eq_true,if_false] at add
  rcases List.mem_cons.mp add with rfl|mem
  · exact ⟨ρ,linked_idle a below (fun hit =>
      Bool.false_ne_true (free.symm.trans (act.mpr hit))) free⟩
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
    have hit : u ∈ satVerts M := by
      apply act.mp
      change activity (key (Introduce.activate p.state.2.2 (f u) c)) (f u) = true
      rw [key_active]
      exact (Introduce.isolated _ _ _ ready.clean free).1
    obtain ⟨θ,pin⟩ := fit_pins p.state.2.2 a.scale _ rfl some c.val (mem_filter.mp c.property).2.2
    let y := Cut.scale Cut.unitScale (Introduce.value p.state.2.2 (f u) c (.inl (f u)))
    let σ := fun i => if i = u then y else θ (ρ i)
    have eq (i) (hi : i ∈ ground M td) : θ (ρ i) = σ i := by
      have ne : i ≠ u := fun e => h.1 (e ▸ (mem_inter.mp hi).1)
      exact (if_neg ne).symm
    exact ⟨σ,linked_add h fit ready (a.rebase h.2.2 θ eq) (below.rebase h.2.2 θ eq)
      hit free c Cut.unitScale pin (show y = σ u by simp [σ])⟩

/-- Construct all original supports and maps for a guided bundle.
The only extra hypotheses concern the scheduling context. No original
forest, decoding, embedding or incidence correspondence is an input. -/
theorem guided_linked (hm : IsMatching G M) (h : td.SubtreeValid G t)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (outside : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    (fit : InjectiveOnBag td.bag f) (hp : p ∈ guided M w td f) :
    ∃ ρ, Linked G M w ρ td f p := by
  induction td generalizing O f p with
  | leaf =>
    rw [guided,List.mem_singleton] at hp
    subst p
    exact ⟨fun _ => 0,linked_leaf h M w _ f⟩
  | introV u c ih =>
    have child : InjectiveOnBag c.bag f := fun i hi j hj =>
      fit i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have cv := NiceTD.ctxValid_introV h ctx
    rw [guided] at hp
    obtain ⟨q,hq,step⟩ := List.mem_flatMap.mp hp
    obtain ⟨add,bit⟩ := List.mem_filter.mp step
    obtain ⟨ρ,A⟩ := ih (f := f) (p := q) h.2.2 cv outside child hq
    exact insert_linked h fit (Cut.guided_ready hm h.2.2 cv outside child hq) A add
      (of_decide_eq_true bit)
  | forgetV u c ih =>
    have after := Cut.guided_ready hm h ctx outside fit hp
    let g := Summary.Bits.Program.restore (c.bag.erase u) f u
    have child : InjectiveOnBag c.bag g := restore_fits _ u f h.1 (NiceTD.bag_card_le h.2) fit
    have cv := NiceTD.ctxValid_forgetV ctx
    rw [guided] at hp
    obtain ⟨q,hq,step⟩ := List.mem_flatMap.mp hp
    obtain ⟨ρ,a,below⟩ := ih (f := g) (p := q) h.2 cv outside child hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp step
    exact ⟨ρ,linked_drop (f := f) h child rfl (Cut.guided_ready hm h.2 cv outside child hq)
      a below (z := z) (of_toList hz) after⟩
  | introE u v c ih =>
    have after := Cut.guided_ready hm h ctx outside fit hp
    have loc : G.edgeSet ⊆ (↑c.introEdges : Set (Sym2 V)) ∪ insert s(u,v) O := by
      intro e he
      rcases outside he with old|out
      · rcases mem_insert.mp old with eq|old
        · exact .inr (.inl eq)
        · exact .inl old
      · exact .inr (.inr out)
    have cv := NiceTD.ctxValid_introE h ctx
    rw [guided] at hp
    obtain ⟨q,hq,step⟩ := List.mem_flatMap.mp hp
    obtain ⟨ρ,a,below⟩ := ih (f := f) (p := q) h.2.2.2.2 cv loc fit hq
    exact ⟨ρ,linked_edge h fit (Cut.guided_ready hm h.2.2.2.2 cv loc fit hq) a below step after⟩
  | join l r il ir =>
    have after := Cut.guided_ready hm h ctx outside fit hp
    have other : InjectiveOnBag r.bag f := by rw [← h.1]; exact fit
    have locL : G.edgeSet ⊆ (↑l.introEdges : Set (Sym2 V)) ∪ (O ∪ ↑r.introEdges) := by
      intro e he
      have hit := outside he
      simp only [NiceTD.introEdges,coe_union,Set.mem_union] at hit ⊢
      tauto
    have locR : G.edgeSet ⊆ (↑r.introEdges : Set (Sym2 V)) ∪ (O ∪ ↑l.introEdges) := by
      intro e he
      have hit := outside he
      simp only [NiceTD.introEdges,coe_union,Set.mem_union] at hit ⊢
      tauto
    have cl := NiceTD.ctxValid_join_left h ctx
    have cr := NiceTD.ctxValid_join_right h ctx
    rw [guided] at hp
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hp
    obtain ⟨y,hy,step⟩ := List.mem_flatMap.mp mem
    obtain ⟨ρ,A⟩ := il (f := f) (p := x) h.2.2.2.1 cl locL fit hx
    obtain ⟨σ,D⟩ := ir (f := f) (p := y) h.2.2.2.2 cr locR other hy
    obtain ⟨c,_,hc⟩ := List.mem_filterMap.mp step
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact merge_linked h fit (Cut.guided_ready hm h.2.2.2.1 cl locL fit hx) A D c (z := z) hz after

theorem Linked.certificate (h : td.RootValid G t) (hm : IsMatching G M)
    (tree : Linked G M w ρ td f p) : IsRankCert G M ρ := by
  obtain ⟨a,_⟩ := tree
  have agree : Agrees M ρ := by
    intro i j he
    apply a.paired i j _ he
    change s(i,j) ∈ (↑td.introEdges : Set (Sym2 V))
    rw [h.2.2]
    exact hm.1 _ he
  apply (pass_iff hm agree).mp
  have run := a.src.run
  rw [a.src.pairs] at run
  unfold Pass
  rw [← h.2.2]
  exact ⟨_,run,a.src.safe⟩

theorem fixed_incidence (h : td.RootValid G t) (hm : IsMatching G M)
    (hp : p ∈ fixedRuns td t w M) :
    ∃ ρ, IsRankCert G M ρ ∧ Linked G M w ρ td (fun _ => 0) p := by
  rw [← guided_root h hm w] at hp
  obtain ⟨ρ,A⟩ := guided_linked hm h.1 (NiceTD.ctxValid_root h)
    (by rw [h.2.2]; exact Set.subset_union_left) (root_fits h) hp
  exact ⟨ρ,A.certificate h hm,A⟩

/-- Transfer the actual bundle, before any sign cancellation, through
the matching partition. Equal list entries need not have unique lifts. -/
theorem bundle_incidence (h : td.RootValid G t) {a : Input V}
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (hp : p ∈ Bundle.expand (instructions a t td)) :
    ∃ M ∈ maskedFamily G a, p ∈ fixedRuns td t a.weight M ∧
      p.weight = signedWeight a.weight M ∧ p.degree = M.card ∧
      ∃ ρ, IsRankCert G M ρ ∧ Linked G M a.weight ρ td (fun _ => 0) p := by
  obtain ⟨M,mem,forced⟩ := List.mem_flatMap.mp ((partition_runs h req).mem_iff.mp hp)
  have member := mem_toList.mp mem
  have hm := (masked_mem.mp member).1
  obtain ⟨weight,degree⟩ := forced_root h hm forced
  exact ⟨M,member,forced,weight,degree,fixed_incidence h hm forced⟩

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.insert_linked
#print axioms URMForestLift.Reduction.Graph.guided_linked
#print axioms URMForestLift.Reduction.Graph.Linked.certificate
#print axioms URMForestLift.Reduction.Graph.fixed_incidence
#print axioms URMForestLift.Reduction.Graph.bundle_incidence
