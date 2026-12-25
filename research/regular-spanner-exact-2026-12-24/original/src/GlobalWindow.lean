import WindowBridge
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem original_global_window_lower_minimal (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {d p q:ℕ}
    (hd:4≤d) (hp:2≤p) (hpd:p≤d) (hn:n=q*(d+p)+d)
    (hpar:(d*p)%2=0) (hne42:(d,p)≠(4,2)) (hne43:(d,p)≠(4,3))
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=d+p-1)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hmin:∀ A':Fin n→Fin n→Bool,
      (∀ x y,A' x y=A' y x)→(∀ x,A' x x=false)→
      (∀ x y,A' x y=true→Q x y)→(∀ x y,Q x y→stripNear A' univ x y)→
      (edgeSet A).card≤(edgeSet A').card) :
    n+(p-1+HubEndpointCheck.sFor d p)≤(edgeSet A).card+q := by
  let k:=d+p-1
  let E:=p-1+HubEndpointCheck.sFor d p
  have hk:5≤k:=by dsimp [k]; omega
  have hk1:k+1=d+p:=by dsimp [k]; omega
  have hr:n%(k+1)=d:=by
    rw [hk1,hn,mul_comm q (d+p),Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : d<d+p)]
  have hq:n/(k+1)=q:=by
    rw [hk1,hn,mul_comm q (d+p),Nat.mul_add_div (by omega : 0<d+p),Nat.div_eq_of_lt (by omega : d<d+p),Nat.add_zero]
  have hsBound:=HubEndpointCheck.sFor_le_dminus2 hd hp hpd hpar hne42 hne43
  have hE:E≤k:=by dsimp [E,k]; omega
  have hbound:∀ C:(cg A hs hl).ConnectedComponent,
      Fintype.card C.supp%(k+1)=n%(k+1) →
      E≤(edgeSet (fun x y=>A (compToFin C x).val (compToFin C y).val)).card+
        Fintype.card C.supp/(k+1)-Fintype.card C.supp := by
    intro C hC
    let m:=Fintype.card C.supp
    let t:=m/(k+1)
    let B:=fun x y:Fin m=>A (compToFin C x).val (compToFin C y).val
    let P:=fun x y:Fin m=>Q (compToFin C x).val (compToFin C y).val
    have hsB:∀ x y,B x y=B y x:=fun _ _=>hs _ _
    have hlB:∀ x,B x x=false:=fun _=>hl _
    have hBP:∀ x y,B x y=true→P x y:=fun _ _ h=>hAQ _ _ h
    have hPs:∀ x y,P x y↔P y x:=fun _ _=>hQsym _ _
    have hPd:∀ x,(univ.filter (P x)).card=k:=fun x=>(comp_degree A hs hl Q hcover C x).trans (hQdeg _)
    have hPl:∀ x,¬P x x:=fun _=>hQloop _
    have hPc:∀ x y,P x y→stripNear B univ x y:=comp_cover A hs hl Q hcover C
    have hBc:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet B) a b:=comp_connected A hs hl C
    have ht:1≤t:=by
      let x:Fin m:=⟨0,comp_pos C⟩
      have hnot:x∉univ.filter (P x):=by simp [P,hQloop]
      have h:=card_le_card (subset_univ (insert x (univ.filter (P x))))
      rw [card_insert_of_notMem hnot,hPd,card_univ,Fintype.card_fin] at h
      exact (Nat.le_div_iff_mul_le (by omega:0<k+1)).2 (by simpa using h)
    have hmres:m%(k+1)=d:=hC.trans hr
    have hm:m=t*(d+p)+d:=by
      have hh:=Nat.div_add_mod m (k+1)
      change (k+1)*t+m%(k+1)=m at hh
      rw [hmres,hk1,mul_comm (d+p) t] at hh
      exact hh.symm
    have hmlarge:k+1<m:=by
      have hh:=Nat.mul_le_mul_right (d+p) ht
      omega
    have hem:m≤(edgeSet B).card:=(core_degree_excess B P (by omega:2≤k) hmlarge hsB hlB hBP hPs hPd hPl hPc hBc).1
    change E≤(edgeSet B).card+t-m
    by_cases ht1:t=1
    · have hm':m=2*d+p:=by rw [ht1,one_mul] at hm; omega
      have hlo:=original_connected_window_lower B P hd hp hpd hm' hpar hne42 hne43 hsB hlB hBP hPs hPd hPl hPc hBc
      dsimp [E]
      omega
    · have ht2:2≤t:=by omega
      by_contra! hcheap
      have hMin:∀ A':Fin m→Fin m→Bool,
          (∀ x y,A' x y=A' y x)→(∀ x,A' x x=false)→
          (∀ x y,A' x y=true→P x y)→(∀ x y,P x y→near A' x y)→
          (edgeSet B).card≤(edgeSet A').card:=by
        intro A' hAs hAl hAP hAc
        exact component_minimal A Q hs hl hAQ hcover hmin C A' hAs hAl hAP (fun x y h=>by simpa [stripNear,near] using hAc x y h)
      have hcheap':t+((edgeSet B).card-m)+2≤p+HubEndpointCheck.sFor d p:=by dsimp [E] at hcheap; omega
      exact original_nonexceptional_periodicity_bound B P hd hp hpd hpar hne42 hne43 ht2 hm hsB hlB hBP hPs hPd hPl hPc hBc hMin hcheap'
  have hh:=graph_cost_lower_from_residue A Q hk hs hl hAQ hQsym hQdeg hQloop hcover (by rw [hr]; omega) hE hbound
  rw [hq] at hh
  exact hh
theorem original_global_window_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {d p q:ℕ}
    (hd:4≤d) (hp:2≤p) (hpd:p≤d) (hn:n=q*(d+p)+d)
    (hpar:(d*p)%2=0) (hne42:(d,p)≠(4,2)) (hne43:(d,p)≠(4,3))
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=d+p-1)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    n+(p-1+HubEndpointCheck.sFor d p)≤(edgeSet A).card+q := by
  let P:=fun e:ℕ=>∃ B:Fin n→Fin n→Bool,
    (∀ x y,B x y=B y x)∧(∀ x,B x x=false)∧
    (∀ x y,B x y=true→Q x y)∧(∀ x y,Q x y→stripNear B univ x y)∧(edgeSet B).card=e
  have hex:∃ e,P e:=⟨(edgeSet A).card,A,hs,hl,hAQ,hcover,rfl⟩
  obtain ⟨B,hBs,hBl,hBQ,hBc,hBe⟩:=Nat.find_spec hex
  have hmin:∀ B':Fin n→Fin n→Bool,
      (∀ x y,B' x y=B' y x)→(∀ x,B' x x=false)→
      (∀ x y,B' x y=true→Q x y)→(∀ x y,Q x y→stripNear B' univ x y)→
      (edgeSet B).card≤(edgeSet B').card:=by
    intro B' hB's hB'l hB'Q hB'c
    rw [hBe]
    exact Nat.find_min' hex (show P (edgeSet B').card from ⟨B',hB's,hB'l,hB'Q,hB'c,rfl⟩)
  have hlo:=original_global_window_lower_minimal B Q hd hp hpd hn hpar hne42 hne43 hBs hBl hBQ hQsym hQdeg hQloop hBc hmin
  exact hlo.trans (Nat.add_le_add_right (hmin A hs hl hAQ hcover) q)
#print axioms original_global_window_lower
#print axioms original_global_window_lower_minimal
end ShapeReduction
