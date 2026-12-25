import ShapeAHubOrNo
open Finset Classical GraphClassRows WindowStructure HubEndpointCheck
namespace ShapeANoHub
variable {n:ℕ}
theorem closed_split_edges (A:Fin n→Fin n→Bool) (W K:Finset (Fin n))
    (hKW:K⊆W) (hs:∀ x y,A x y=A y x)
    (hclosed:∀ x∈K,∀ y∈W,A x y=true→y∈K) :
    (insideEdges A W).card=(insideEdges A K).card+(insideEdges A (W\K)).card := by
  let O:=W\K
  have hpart:∀ x∈W,x∈K∨x∈O:=by
    intro x hx
    by_cases h:x∈K
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.mpr ⟨hx,h⟩)
  have heq:insideEdges A W=insideEdges A K∪insideEdges A O:=by
    ext e
    simp only [insideEdges,mem_filter,mem_union]
    constructor
    · rintro ⟨he,h1,h2⟩
      have hA:A e.1 e.2=true:=(mem_filter.mp he).2.2
      rcases hpart e.1 h1 with ha|ha <;> rcases hpart e.2 h2 with hb|hb
      · exact Or.inl ⟨he,ha,hb⟩
      · exact ((mem_sdiff.mp hb).2 (hclosed e.1 ha e.2 h2 hA)).elim
      · exact ((mem_sdiff.mp ha).2 (hclosed e.2 hb e.1 h1 (by rw [hs]; exact hA))).elim
      · exact Or.inr ⟨he,ha,hb⟩
    · rintro (⟨he,h1,h2⟩|⟨he,h1,h2⟩)
      · exact ⟨he,hKW h1,hKW h2⟩
      · exact ⟨he,(mem_sdiff.mp h1).1,(mem_sdiff.mp h2).1⟩
  have hdis:Disjoint (insideEdges A K) (insideEdges A O):=by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact (mem_sdiff.mp (mem_filter.mp he').2.1).2 (mem_filter.mp he).2.1
  rw [heq,card_union_of_disjoint hdis]
#print axioms closed_split_edges

theorem hub_edges_erase (A:Fin n→Fin n→Bool) (W:Finset (Fin n)) (b:Fin n)
    (hb:b∈W) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false) :
    (insideEdges A W).card=(nbr A b∩W).card+(insideEdges A (W.erase b)).card := by
  let J:=inducedAdj A W
  have hE:edgeSet J=insideEdges A W:=by
    ext e
    simp only [edgeSet,insideEdges,mem_filter,mem_univ,true_and, J,inducedAdj_true]
    tauto
  have heq:edgeSet J=incidentEdges J b∪insideEdges J (W.erase b):=by
    ext e
    simp only [incidentEdges,insideEdges,mem_filter,mem_union]
    constructor
    · intro he
      have hAW:=inducedAdj_true.mp (mem_filter.mp he).2.2
      by_cases hh:e.1=b∨e.2=b
      · exact Or.inl ⟨he,hh⟩
      · exact Or.inr ⟨he,mem_erase.mpr ⟨fun h=>hh (Or.inl h),hAW.1⟩,mem_erase.mpr ⟨fun h=>hh (Or.inr h),hAW.2.1⟩⟩
    · tauto
  have hdis:Disjoint (incidentEdges J b) (insideEdges J (W.erase b)):=by
    apply Finset.disjoint_left.mpr
    intro e h1 h2
    rcases (mem_filter.mp h1).2 with h|h
    · exact (mem_erase.mp (mem_filter.mp h2).2.1).1 h
    · exact (mem_erase.mp (mem_filter.mp h2).2.2).1 h
  have hcard:=congrArg Finset.card heq
  rw [card_union_of_disjoint hdis,incident_card (inducedAdj_symm hs) (inducedAdj_loop hl),inducedInsideEdges (erase_subset _ _),hE] at hcard
  have hN:nbr J b=nbr A b∩W:=by
    ext x
    simp [nbr,J,inducedAdj_true,hb,and_comm]
  rw [←nbr_card,hN] at hcard
  exact hcard
#print axioms hub_edges_erase
theorem root_component_geometry (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (b q:Fin n) {d p w:ℕ}
    (hd:1≤d) (hp:1≤p) (hb:b∉W) (hq:q∈roots (inducedAdj A W) b W)
    (hU:U.card=d)
    (hUK:U⊆comp (inducedAdj A W) b q)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=d+p-1)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W)
    (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hw:(insideEdges A W).card=w+d) :
    let K:=comp (inducedAdj A W) b q
    let O:=W\K
    let L:=K\U
    let r:=K.card-(d+p)
    let m:=(insideEdges A K).card+2-K.card
    let e:=(insideEdges A O).card
    K⊆W ∧
    (∀ x∈K,∀ y∈W,A x y=true→y∈K) ∧
    (∀ x∈O,∀ y∈W,A x y=true→y∈O) ∧
    (∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet (reindex A K)) a b) ∧
    K=U∪L ∧ Disjoint U L ∧ L.card=p+r ∧ 1≤m ∧
    (insideEdges A K).card+2=K.card+m ∧ w+2=p+m+r+e := by
  let J:=inducedAdj A W
  let K:=comp J b q
  let O:=W\K
  let L:=K\U
  let r:=K.card-(d+p)
  let m:=(insideEdges A K).card+2-K.card
  let e:=(insideEdges A O).card
  have hqW:q∈W:=(mem_erase.mp (mem_filter.mp hq).1).2
  have hKW:K⊆W:=subset_trans (inducedComp_subset hqW) (erase_subset _ _)
  have hKclosed:∀ x∈K,∀ y∈W,A x y=true→y∈K:=by
    intro x hx y hy hA
    exact generic_near_component hb hqW hx hy (Or.inr (Or.inl hA))
  have hOclosed:∀ x∈O,∀ y∈W,A x y=true→y∈O:=by
    intro x hx y hy hA
    exact mem_sdiff.mpr ⟨hy,fun hyK=>(mem_sdiff.mp hx).2 (hKclosed y hyK x (mem_sdiff.mp hx).1 (by rw [hs]; exact hA))⟩
  have hJconn:=reindex_connected (G:=J) (u:=b) (x0:=q) (inducedAdj_symm hs) (inducedAdj_loop hl)
  have hAJ:reindex J K=reindex A K:=by
    funext i j
    change inducedAdj A W (pick K i) (pick K j)=A (pick K i) (pick K j)
    simp [inducedAdj,hKW (pick_mem K i),hKW (pick_mem K j)]
  rw [hAJ] at hJconn
  have hKL:K=U∪L:=by dsimp [L]; exact (union_sdiff_of_subset hUK).symm
  have hUL:Disjoint U L:=by
    apply Finset.disjoint_left.mpr
    intro x hx hxL
    exact (mem_sdiff.mp hxL).2 hx
  have hUn:U.Nonempty:=card_pos.mp (by omega)
  obtain ⟨x,hx⟩:=hUn
  have hQsub:insert x (univ.filter (Q x))⊆K:=by
    intro y hy
    rcases mem_insert.mp hy with he|hy
    · exact he ▸ hUK hx
    · have hQ:Q x y:=(mem_filter.mp hy).2
      exact generic_near_component hb hqW (hUK hx) (hQW x hx y hQ) (hQnear x hx y hQ)
  have hKsize:=card_le_card hQsub
  rw [card_insert_of_notMem (by simp [hQloop]),hQdeg] at hKsize
  have hKcard:K.card=d+p+r:=by dsimp [r]; omega
  have hLsize:=card_sdiff_add_card_eq_card hUK
  change L.card+U.card=K.card at hLsize
  rw [hU,hKcard] at hLsize
  have hEs:=centre_component_size hs hl hq
  change K.card≤(insideEdges A K).card+1 at hEs
  have hm:1≤m:=by dsimp [m]; omega
  have heK:(insideEdges A K).card+2=K.card+m:=by dsimp [m]; omega
  have hE:=closed_split_edges A W K hKW hs hKclosed
  change (insideEdges A W).card=(insideEdges A K).card+e at hE
  change K⊆W ∧ (∀ x∈K,∀ y∈W,A x y=true→y∈K) ∧ (∀ x∈O,∀ y∈W,A x y=true→y∈O) ∧ (∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet (reindex A K)) a b) ∧ K=U∪L ∧ Disjoint U L ∧ L.card=p+r ∧ 1≤m ∧ (insideEdges A K).card+2=K.card+m ∧ w+2=p+m+r+e
  exact ⟨hKW,hKclosed,hOclosed,hJconn,hKL,hUL,by omega,hm,heK,by omega⟩
#print axioms root_component_geometry
end ShapeANoHub
