import URMIncRep
import URMCutFollow

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Summary.Bits.Program Numbering URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {ρ σ : V → ℚ} {u v : V}
    {w : Sym2 V → ℤ} {p q : Bundle (t+1)}

theorem follow_insert (h : (NiceTD.introV u td).SubtreeValid G t)
    (fit : InjectiveOnBag (insert u td.bag) f) (ready : Cut.Ready M td f p.state.2.2)
    (A : Linked G M w ρ td f p) :
    ∃ q ∈ Bundle.add (f u) p, (activity q.state (f u) = true ↔ u ∈ satVerts M) ∧
      Linked G M w ρ (.introV u td) f q := by
  obtain ⟨a,below⟩ := A
  have free := ready.vacant h fit
  simp only [Bundle.add,free,Bool.false_eq_true,if_false]
  by_cases hit : u ∈ satVerts M
  · obtain ⟨c,η,pin,fresh⟩ := Cut.intro_code p.state.2.2 a.scale (f u) (ρ u)
    have mem : c ∈ insertCodes p.state.2.2 := by
      simp only [insertCodes,enumerate,mem_sort,mem_attach]
    refine ⟨Bundle.activate (f u) p c,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,mem,rfl⟩),
      iff_of_true ?_ hit,linked_add h fit ready a below hit free c η pin fresh⟩
    change activity (key (Introduce.activate p.state.2.2 (f u) c)) (f u) = true
    rw [key_active]
    exact (Introduce.isolated _ _ _ ready.clean free).1
  · exact ⟨p,List.mem_cons.mpr (.inl rfl),
      iff_of_false (fun bit => Bool.false_ne_true (free.symm.trans bit)) hit,
      linked_idle a below hit free⟩

theorem follow_merge (cert : IsRankCert G M ρ) (h : (NiceTD.join l r).SubtreeValid G t)
    (fit : InjectiveOnBag l.bag f)
    (L : Cut.Ready M l f p.state.2.2) (R : Cut.Ready M r f q.state.2.2)
    (lc : Covers l.bag f (M ∩ l.introEdges) p.state.2.2.2.1)
    (rc : Covers r.bag f (M ∩ r.introEdges) q.state.2.2.2.1)
    (A : Linked G M w ρ l f p) (D : Linked G M w ρ r f q)
    (after : ∀ y ∈ Bundle.merge p q, Cut.Ready M (.join l r) f y.state.2.2) :
    ∃ y ∈ Bundle.merge p q, Linked G M w ρ (.join l r) f y := by
  obtain ⟨a,left⟩ := A
  obtain ⟨d,right⟩ := D
  have fit' : InjectiveOnBag r.bag f := by rw [← h.1]; exact fit
  have same (i) (hi : p.state.2.2.1 i = true) :
      Cut.scale a.scale (vertexRank p.state.2.2 i) = Cut.scale d.scale (vertexRank q.state.2.2 i) := by
    obtain ⟨v,rfl⟩ := L.cover i hi
    have other : v.val ∈ boundary M r := by rw [boundary,← h.1]; exact v.property
    exact (a.ranks _ v.property).trans (d.ranks _ other).symm
  obtain ⟨c,η,lp,rp⟩ := Cut.join_code p.state.2.2 q.state.2.2 a.scale d.scale
    (L.compatible R h fit lc rc cert.1) same
  have test := (Cut.join_step h L R (a.rep h.2.2.2.1 fit L) (d.rep h.2.2.2.2 fit' R)
    c η lp rp).1
  obtain ⟨z,hz⟩ := Cut.present_option (test.mpr (Cut.cert_safe cert h))
  have mem : c ∈ joinCodes p.state.2.2 q.state.2.2 := by
    simp only [joinCodes,enumerate,mem_sort,mem_attach]
  have step : Bundle.combine p q c z ∈ Bundle.merge p q :=
    List.mem_filterMap.mpr ⟨c,mem,Option.map_eq_some_iff.mpr ⟨z,hz,rfl⟩⟩
  exact ⟨_,step,linked_join h fit L a d left right c η lp rp (z := z) hz (after _ step)⟩

/-- Prescribe one rank assignment on all original vertices in advance.
All nodes are decoded at that assignment, including both children of
every join. No rescaling of the supplied certificate is needed. -/
theorem follow_incidence (cert : IsRankCert G M ρ) (w : Sym2 V → ℤ) (h : td.SubtreeValid G t)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (outside : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    (f : V → Fin (t+1)) (fit : InjectiveOnBag td.bag f) :
    ∃ p ∈ guided M w td f, Linked G M w ρ td f p := by
  induction td generalizing O f with
  | leaf => exact ⟨Bundle.start _,by simp [guided],linked_leaf h M w ρ f⟩
  | introV u c ih =>
    have sub : InjectiveOnBag c.bag f := fun i hi j hj =>
      fit i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have cv := NiceTD.ctxValid_introV h ctx
    obtain ⟨p,hp,A⟩ := ih h.2.2 cv outside f sub
    obtain ⟨q,hq,bit,parent⟩ :=
      follow_insert h fit (Cut.guided_ready cert.1 h.2.2 cv outside sub hp) A
    refine ⟨q,?_,parent⟩
    rw [guided]
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_filter.mpr ⟨hq,decide_eq_true bit⟩⟩
  | forgetV u c ih =>
    let g := Summary.Bits.Program.restore (c.bag.erase u) f u
    have child : InjectiveOnBag c.bag g := restore_fits _ u f h.1 (NiceTD.bag_card_le h.2) fit
    have cv := NiceTD.ctxValid_forgetV ctx
    obtain ⟨p,hp,a,below⟩ := ih h.2 cv outside g child
    have loc (y) (hy : s(u,y) ∈ M) : s(u,y) ∈ c.introEdges :=
      (outside (cert.1.1 _ hy)).resolve_right (NiceTD.forgetV_no_outside_edge h ctx y)
    have ready := Cut.guided_ready cert.1 h.2 cv outside child hp
    obtain ⟨q,hq,_⟩ := Cut.follow_drop (f := f) (p := p) h child
      (fun _ hi => if_neg (mem_erase.mp hi).1) ready (a.rep h.2 child ready)
      (Cut.guided_bits cert.1 h.2 cv outside child hp) cert.1 loc
    have mem : q ∈ guided M w (.forgetV u c) f := by
      rw [guided]
      exact List.mem_flatMap.mpr ⟨p,hp,hq⟩
    have after := Cut.guided_ready cert.1 h ctx outside fit mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact ⟨_,mem,linked_drop (f := f) h child rfl ready a below (z := z) (of_toList hz) after⟩
  | introE u v c ih =>
    have loc : G.edgeSet ⊆ (↑c.introEdges : Set (Sym2 V)) ∪ insert s(u,v) O := by
      intro e he
      rcases outside he with old|out
      · rcases mem_insert.mp old with eq|old
        · exact .inr (.inl eq)
        · exact .inl old
      · exact .inr (.inr out)
    have cv := NiceTD.ctxValid_introE h ctx
    have sub := h.2.2.2.2
    obtain ⟨p,hp,a,below⟩ := ih sub cv loc f fit
    have ready := Cut.guided_ready cert.1 sub cv loc fit hp
    obtain ⟨q,hq,_⟩ := Cut.follow_edge (p := p) h fit ready (a.rep sub fit ready)
      (Cut.guided_bits cert.1 sub cv loc fit hp) cert (w s(u,v))
    have mem : q ∈ guided M w (.introE u v c) f := by
      rw [guided]
      exact List.mem_flatMap.mpr ⟨p,hp,hq⟩
    exact ⟨_,mem,linked_edge h fit ready a below hq (Cut.guided_ready cert.1 h ctx outside fit mem)⟩
  | join l r il ir =>
    have other : InjectiveOnBag r.bag f := by rw [← h.1]; exact fit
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
    have cl := NiceTD.ctxValid_join_left h ctx
    have cr := NiceTD.ctxValid_join_right h ctx
    have hl := h.2.2.2.1
    have hr := h.2.2.2.2
    obtain ⟨p,hp,A⟩ := il hl cl locL f fit
    obtain ⟨q,hq,D⟩ := ir hr cr locR f other
    have member (y) (hy : y ∈ Bundle.merge p q) : y ∈ guided M w (.join l r) f := by
      rw [guided]
      exact List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,hy⟩⟩
    obtain ⟨y,hy,tree⟩ := follow_merge cert h fit (Cut.guided_ready cert.1 hl cl locL fit hp)
      (Cut.guided_ready cert.1 hr cr locR other hq) (Cut.guided_bits cert.1 hl cl locL fit hp)
      (Cut.guided_bits cert.1 hr cr locR other hq) A D
      (fun z hz => Cut.guided_ready cert.1 h ctx outside fit (member z hz))
    exact ⟨_,member _ hy,tree⟩

theorem certificate_iff_linked (h : td.RootValid G t) (hm : IsMatching G M)
    (w : Sym2 V → ℤ) (ρ : V → ℚ) :
    IsRankCert G M ρ ↔
      ∃ p ∈ fixedRuns td t w M, Linked G M w ρ td (fun _ => 0) p := by
  constructor
  · intro cert
    rw [← guided_root h hm w]
    exact follow_incidence cert w h.1 (NiceTD.ctxValid_root h)
      (by rw [h.2.2]; exact Set.subset_union_left) _ (root_fits h)
  · rintro ⟨p,_,A⟩
    exact A.certificate h hm

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.follow_insert
#print axioms URMForestLift.Reduction.Graph.follow_merge
#print axioms URMForestLift.Reduction.Graph.follow_incidence
#print axioms URMForestLift.Reduction.Graph.certificate_iff_linked
