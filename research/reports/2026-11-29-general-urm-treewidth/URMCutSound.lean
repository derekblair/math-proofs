import URMCutIntro
import URMCutEdge

namespace URMForestLift.Reduction.Cut
open Finset Summary.Bits Summary.Bits.Program URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {w : Sym2 V → ℤ} {p q : Bundle (t+1)}

theorem guided_ready (hm : IsMatching G M) (h : td.SubtreeValid G t)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (outside : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    (fit : InjectiveOnBag td.bag f) (hp : p ∈ guided M w td f) :
    Ready M td f p.state.2.2 := by
  rw [guided_eq hm w h ctx outside f fit] at hp
  obtain ⟨mem,aligned⟩ := List.mem_filter.mp hp
  have bits : Aligned M td.bag f p := @of_decide_eq_true _ (Classical.propDecidable _) aligned
  refine ⟨(forced_good _ _ mem).1,bits,?_⟩
  have hist : Bundle.read (0 : ℤ) p ∈
      URMChoice.histories (compile (0 : ℤ) (schedule (fixedInput w M) td f)) := by
    rw [← (Bundle.expansion (0 : ℤ) _).2]
    exact List.mem_map.mpr ⟨p,mem,rfl⟩
  intro i hi
  obtain ⟨v,hv,rfl⟩ := (history_activity _ _ h f _ hist).1 i hi
  exact ⟨⟨v,mem_inter.mpr ⟨hv,(bits v hv).mp hi⟩⟩,rfl⟩

theorem realize_leaf (M : Finset (Sym2 V)) (f : V → Fin (t+1)) :
    Realized M .leaf f (Bundle.start (t+1)).state.2.2 := by
  have none (v : ↥(Graph.boundary M (.leaf : NiceTD V))) : False :=
    notMem_empty _ (mem_inter.mp v.property).1
  refine ⟨fun _ => 0,unitScale,?_,?_,?_,?_,?_⟩
  · intro w _
    exact (free_iff _ _).mpr (fun i hi => (notMem_empty _ hi.1).elim)
  · intro a b he
    exact (notMem_empty _ he).elim
  · exact fun v hv => (none ⟨v,hv⟩).elim
  · apply (cuts_eq ..).mpr
    exact fun _ i => (none i).elim
  · have empty : liveRanks (canonical (initial (t+1))) = ∅ :=
      card_eq_zero.mp ((liveRanks_card _).trans (initial_count _))
    change readRanks (canonical (initial (t+1))) unitScale ⊆ _
    simp [readRanks,empty]

theorem offer_state (i j : Fin (t+1)) (take : Bool) (v : ℤ)
    (hq : q ∈ Bundle.insertEdge i j take take v p) :
    ∃ z, Edge.branch p.state.2.2 i j take = some z ∧ q.state = key z.2.2.1 := by
  cases take <;>
    simp only [Bundle.insertEdge,Bool.false_eq_true,if_false,if_true,List.append_nil,
      List.nil_append,Bundle.offer] at hq
  all_goals
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact ⟨z,of_toList hz,rfl⟩

/-- Soundness for *each* guided list member, independently of profile
multiplicities or the value of the signed sum. -/
theorem guided_realized (hm : IsMatching G M) (h : td.SubtreeValid G t)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (outside : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    (fit : InjectiveOnBag td.bag f) (hp : p ∈ guided M w td f) :
    Ready M td f p.state.2.2 ∧ Realized M td f p.state.2.2 := by
  induction td generalizing O f p with
  | leaf =>
    refine ⟨guided_ready hm h ctx outside fit hp,?_⟩
    rw [guided,List.mem_singleton] at hp
    subst p
    exact realize_leaf M f
  | introV u c ih =>
    refine ⟨guided_ready hm h ctx outside fit hp,?_⟩
    have child : InjectiveOnBag c.bag f := fun i hi j hj =>
      fit i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    rw [guided] at hp
    obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp hp
    obtain ⟨ready,a⟩ := ih (f := f) (p := q)
      h.2.2 (NiceTD.ctxValid_introV h ctx) outside child hq
    obtain ⟨add,bit⟩ := List.mem_filter.mp mem
    have decideBit : activity p.state (f u) = true ↔ u ∈ satVerts M := @of_decide_eq_true _ (Classical.propDecidable _) bit
    unfold Bundle.add at add
    cases free : q.state.2.2.1 (f u) with
    | true => simp [free] at add
    | false =>
      simp only [free,Bool.false_eq_true,if_false] at add
      rcases List.mem_cons.mp add with rfl|mem
      · obtain ⟨σ,ψ,rep⟩ := a
        exact ⟨σ,ψ,rep.inactive (fun hit =>
          Bool.false_ne_true (free.symm.trans (decideBit.mpr hit)))⟩
      · obtain ⟨code,_,rfl⟩ := List.mem_map.mp mem
        have hit : u ∈ satVerts M := by
          apply decideBit.mp
          change activity (key (Introduce.activate q.state.2.2 (f u) code)) (f u) = true
          rw [key_active]
          exact (Introduce.isolated _ _ _ ready.clean free).1
        obtain ⟨σ,ψ,rep,_⟩ := Realized.activate h fit ready a free hit code
        exact ⟨σ,ψ,rep⟩
  | forgetV u c ih =>
    refine ⟨guided_ready hm h ctx outside fit hp,?_⟩
    let g := Summary.Bits.Program.restore (c.bag.erase u) f u
    have child : InjectiveOnBag c.bag g := restore_fits _ u f h.1 (NiceTD.bag_card_le h.2) fit
    rw [guided] at hp
    obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp hp
    obtain ⟨ready,ρ,φ,rep⟩ := ih (f := g) (p := q)
      h.2 (NiceTD.ctxValid_forgetV ctx) outside child hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ψ,parent,_⟩ := rep.forget (f := f) ready child h.1
      (fun _ hi => if_neg (mem_erase.mp hi).1) (z := z) (of_toList hz)
    exact ⟨ρ,ψ,parent⟩
  | introE u v c ih =>
    refine ⟨guided_ready hm h ctx outside fit hp,?_⟩
    have loc : G.edgeSet ⊆ (↑c.introEdges : Set (Sym2 V)) ∪ insert s(u,v) O := by
      intro e he
      rcases outside he with old|out
      · rcases mem_insert.mp old with eq|old
        · exact .inr (.inl eq)
        · exact .inl old
      · exact .inr (.inr out)
    rw [guided] at hp
    obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp hp
    obtain ⟨ready,a⟩ := ih (f := f) (p := q)
      h.2.2.2.2 (NiceTD.ctxValid_introE h ctx) loc fit hq
    obtain ⟨z,hz,eq⟩ := offer_state _ _ _ _ mem
    rw [eq]
    obtain ⟨σ,ψ,rep⟩ := a
    exact ⟨σ,rep.edge h fit ready (z := z) hz⟩
  | join l r il ir =>
    refine ⟨guided_ready hm h ctx outside fit hp,?_⟩
    have fit' : InjectiveOnBag r.bag f := by rw [← h.1]; exact fit
    have locL : G.edgeSet ⊆ (↑l.introEdges : Set (Sym2 V)) ∪ (O ∪ ↑r.introEdges) := by
      intro i hi
      have hit := outside hi
      simp only [NiceTD.introEdges,coe_union,Set.mem_union] at hit ⊢
      tauto
    have locR : G.edgeSet ⊆ (↑r.introEdges : Set (Sym2 V)) ∪ (O ∪ ↑l.introEdges) := by
      intro i hi
      have hit := outside hi
      simp only [NiceTD.introEdges,coe_union,Set.mem_union] at hit ⊢
      tauto
    rw [guided] at hp
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,step⟩ := List.mem_flatMap.mp mem
    obtain ⟨left,A⟩ := il (f := f) (p := a)
      h.2.2.2.1 (NiceTD.ctxValid_join_left h ctx) locL fit ha
    obtain ⟨right,D⟩ := ir (f := f) (p := b)
      h.2.2.2.2 (NiceTD.ctxValid_join_right h ctx) locR fit' hb
    obtain ⟨code,_,hc⟩ := List.mem_filterMap.mp step
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact Realized.join h fit left right A D code (z := z) hz

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.guided_ready
#print axioms URMForestLift.Reduction.Cut.realize_leaf
#print axioms URMForestLift.Reduction.Cut.offer_state
#print axioms URMForestLift.Reduction.Cut.guided_realized
