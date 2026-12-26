import GlobalRigidityCost
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem original_global_low_residue_lower_aux (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k r q:ℕ}
    (hk:5≤k) (hr:1≤r) (hrk:r≤k) (hr2:r≠2) (hn:n=q*(k+1)+r)
    (horder:∀ m e:ℕ,m=k+1+r→GoodSeed k m e→2*m≤e+max (r+5) (2*r+2))
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    n+(if r=1 then k-3 else k-r)≤(edgeSet A).card+q := by
  let E:=if r=1 then k-3 else k-r
  have hE:E≤k-3:=by dsimp [E]; split <;> omega
  have hEr:E≤k-r:=by dsimp [E]; split <;> omega
  have hrmod:n%(k+1)=r:=by rw [hn,mul_comm q (k+1),Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : r<k+1)]
  have hq:n/(k+1)=q:=by rw [hn,mul_comm q (k+1),Nat.mul_add_div (by omega : 0<k+1),Nat.div_eq_of_lt (by omega : r<k+1),Nat.add_zero]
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
    have hmres:m%(k+1)=r:=hC.trans hrmod
    have hm:m=t*(k+1)+r:=by
      have hh:=Nat.div_add_mod m (k+1)
      change (k+1)*t+m%(k+1)=m at hh
      rw [hmres,mul_comm (k+1) t] at hh
      exact hh.symm
    have hmlarge:k+1<m:=by
      have hh:=Nat.mul_le_mul_right (k+1) ht
      omega
    have hem:m≤(edgeSet B).card:=(core_degree_excess B P (by omega:2≤k) hmlarge hsB hlB hBP hPs hPd hPl hPc hBc).1
    change E≤(edgeSet B).card+t-m
    by_cases ht1:t=1
    · have hm':m=k+1+r:=by rw [ht1,one_mul] at hm; exact hm
      have hlo:=horder m (edgeSet B).card hm' ⟨B,P,hsB,hlB,hPs,hPl,hPd,hBP,hPc,rfl⟩
      dsimp [E]
      split <;> omega
    · have ht2:2≤t:=by omega
      by_contra! hcheap
      exact original_low_residue_periodicity_bound B P hk ht2 hr hrk hm hsB hlB hBP hPs hPd hPl hPc hBc (by omega) (by omega) (fun hr1=>by dsimp [E] at hcheap; rw [ite_eq_left hr1] at hcheap; omega)
  have hh:=graph_cost_lower_from_residue A Q hk hs hl hAQ hQsym hQdeg hQloop hcover (by rw [hrmod]; omega) (by omega : E≤k) hbound
  rw [hq] at hh
  exact hh
#print axioms original_global_low_residue_lower_aux
end ShapeReduction
