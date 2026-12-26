import GlobalRigidityCost
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem connected_six_four_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (hn:n=11)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=6)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b) :
    n+3≤(edgeSet A).card := by
  by_contra! hc
  have hdeg:∀ x,GraphClassRows.d A x≤6:=by
    intro x
    rw [←nbr_card,←hQdeg x]
    exact card_le_card (fun y hy=>mem_filter.mpr ⟨mem_univ _,hAQ x y (mem_filter.mp hy).2⟩)
  by_cases hu:∀ x,GraphClassRows.d A x<6
  · have h:=window_no_full_degree_sharp A Q (k:=6) (r:=4) (by decide) (by decide) (by decide) (by omega) (by omega)
      hs hl hAQ hQsym hQdeg hQloop hcover hconn hu
    omega
  push Not at hu
  obtain ⟨u,hu⟩:=hu
  have hu':GraphClassRows.d A u=6:=Nat.le_antisymm (hdeg u) hu
  let F:=partnerComplement Q
  have hf:∀ x,GraphClassRows.d F x=4:=partnerComplement_degree Q (by omega) hQdeg hQloop
  have hPos:0<(nbr F u).card:=by rw [nbr_card,hf]; decide
  obtain ⟨x0,hx⟩:=card_pos.mp hPos
  have hx0:F u x0=true:=(mem_filter.mp hx).2
  have hsF:=partnerComplement_symm Q hQsym
  have hlF:=partnerComplement_loop Q
  have hdis:=partnerComplement_disjoint A Q hAQ
  have hcov:=partnerComplement_cover A Q hcover
  let K:=comp A u x0
  let O:=outside A u x0
  let r:=4-1-O.card
  let m:=(insideEdges A K).card+2-K.card
  obtain ⟨_,_,hKC,_⟩:=window_counts (d:=4) (p:=3) (by decide) (by decide) (by omega) hs hsF hl hlF hdis hf hcov hx0
  change K.card=4+3+r at hKC
  have hconnK:=reindex_connected (u:=u) (x0:=x0) hs hl
  have hE: (edgeSet (reindex A K)).card=(insideEdges A K).card:=reindex_edges K
  have hlow:=connected_edges_lower (show 1≤K.card by omega) hconnK
  have hpart:=edge_partition (u:=u) (x0:=x0) hs hl
  change (edgeSet A).card=GraphClassRows.d A u+(insideEdges A K).card+(insideEdges A O).card at hpart
  have hmr:m+r≤2:=by rw [hE] at hlow; dsimp [m]; omega
  have hcheap:(edgeSet A).card+2*4+3≤2*n+HubEndpointCheck.sFor 4 3:=by
    have hcr:4≤HubEndpointCheck.cr 12:=by
      by_contra! h
      have hh:HubEndpointCheck.cr 12≤3:=by omega
      have he:12≤3*3:=(HubEndpointCheck.cr_le_iff 12 3).mp hh
      omega
    have hsf:3≤HubEndpointCheck.sFor 4 3:=by
      unfold HubEndpointCheck.sFor
      change 3≤max (HubEndpointCheck.cr 12) 3+HubEndpointCheck.strip 3 2-1
      have hh:=le_max_left (HubEndpointCheck.cr 12) 3
      omega
    omega
  have H:=cheap_window_full_second_hub (d:=4) (p:=3) (by decide) (by decide) (by decide) (by omega) (by decide)
    hs hsF hl hlF hdis hf hcov hx0 (by omega) hcheap
  change (4,3,m,r)=(4,3,2,1) ∨ 4-1≤m+r ∨
    ∃ b:Fin K.card,F u (pick K b)=true ∧ GraphClassRows.d (reindex A K) b=4+3-1 ∧
      ∀ j,F u (pick K j)=true→j≠b → reindex A K b j=true at H
  rcases H with H|H|⟨b,hb,hfull,hAdj⟩
  · have hm:=congrArg (fun t:ℕ×ℕ×ℕ×ℕ=>t.2.2.1) H
    have hr:=congrArg (fun t:ℕ×ℕ×ℕ×ℕ=>t.2.2.2) H
    simp only at hm hr
    omega
  · omega
  · have hM:=actual_second_hub_counting (d:=4) (p:=3) (by decide) (by decide) (by omega) hs hsF hl hlF hdis hf hcov hx0 b hb hfull hAdj
    change max (HubEndpointCheck.cr (2*3*(4+1-3))) (4+1-3+1-(4+1-3)/(2*3))≤m+r at hM
    have hnum:=le_max_right (HubEndpointCheck.cr (2*3*(4+1-3))) (4+1-3+1-(4+1-3)/(2*3))
    omega
#print axioms connected_six_four_lower
theorem original_global_six_four_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {q:ℕ}
    (hn:n=q*7+4)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=6)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    n+4≤(edgeSet A).card+q := by
  have hr:n%7=4:=by omega
  have hq:n/7=q:=by omega
  rw [←hq]
  apply graph_cost_lower_from_residue A Q (k:=6) (E:=4) (by decide) hs hl hAQ hQsym hQdeg hQloop hcover (by omega) (by decide)
  intro C hC
  let m:=Fintype.card C.supp
  let t:=m/7
  let B:=fun x y:Fin m=>A (compToFin C x).val (compToFin C y).val
  let P:=fun x y:Fin m=>Q (compToFin C x).val (compToFin C y).val
  have hsB:∀ x y,B x y=B y x:=fun _ _=>hs _ _
  have hlB:∀ x,B x x=false:=fun _=>hl _
  have hBP:∀ x y,B x y=true→P x y:=fun _ _=>hAQ _ _
  have hPs:∀ x y,P x y↔P y x:=fun _ _=>hQsym _ _
  have hPd:∀ x,(univ.filter (P x)).card=6:=fun x=>(comp_degree A hs hl Q hcover C x).trans (hQdeg _)
  have hPl:∀ x,¬P x x:=fun _=>hQloop _
  have hPc:∀ x y,P x y→stripNear B univ x y:=comp_cover A hs hl Q hcover C
  have hBc:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet B) a b:=comp_connected A hs hl C
  have ht:1≤t:=by
    let x:Fin m:=⟨0,comp_pos C⟩
    have hnot:x∉univ.filter (P x):=by simp [P,hQloop]
    have h:=card_le_card (subset_univ (insert x (univ.filter (P x))))
    rw [card_insert_of_notMem hnot,hPd,card_univ,Fintype.card_fin] at h
    dsimp [t]
    omega
  have hmres:m%7=4:=hC.trans hr
  have hm:m=t*7+4:=by dsimp [t]; omega
  have hmlarge:7<m:=by omega
  have hem:m≤(edgeSet B).card:=(core_degree_excess B P (k:=6) (by decide) hmlarge hsB hlB hBP hPs hPd hPl hPc hBc).1
  change 4≤(edgeSet B).card+t-m
  by_cases ht1:t=1
  · have he:=connected_six_four_lower B P (by omega) hsB hlB hBP hPs hPd hPl hPc hBc
    omega
  · have hnon:¬7∣m:=by omega
    have he:4≤2*((edgeSet B).card-m):=by
      by_contra! he
      apply hnon
      exact connected_regular_rigidity B P (k:=6) (by decide) (by omega) hsB hlB hBP hPs hPd hPl hPc hBc (by omega)
    omega
#print axioms original_global_six_four_lower
end ShapeReduction
