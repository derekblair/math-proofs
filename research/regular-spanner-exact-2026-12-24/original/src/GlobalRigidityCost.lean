import GlobalWindow
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem original_global_rigidity_cost_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:5≤k) (hres:n%(k+1)≠0)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    n+(k+1)/2≤(edgeSet A).card+n/(k+1) := by
  apply graph_cost_lower_from_residue A Q hk hs hl hAQ hQsym hQdeg hQloop hcover hres (by omega)
  intro C hC
  let m:=Fintype.card C.supp
  let t:=m/(k+1)
  let r:=m%(k+1)
  let B:=fun x y:Fin m=>A (compToFin C x).val (compToFin C y).val
  let P:=fun x y:Fin m=>Q (compToFin C x).val (compToFin C y).val
  have hPd:∀ x,(univ.filter (P x)).card=k:=fun x=>(comp_degree A hs hl Q hcover C x).trans (hQdeg _)
  have ht:1≤t:=by
    let x:Fin m:=⟨0,comp_pos C⟩
    have hnot:x∉univ.filter (P x):=by simp [P,hQloop]
    have h:=card_le_card (subset_univ (insert x (univ.filter (P x))))
    rw [card_insert_of_notMem hnot,hPd,card_univ,Fintype.card_fin] at h
    exact (Nat.le_div_iff_mul_le (by omega:0<k+1)).2 (by simpa using h)
  have hr:1≤r:=by change m%(k+1)=n%(k+1) at hC; change 1≤m%(k+1); omega
  have hrk:r≤k:=by
    have h:=Nat.mod_lt m (by omega:0<k+1)
    change m%(k+1)≤k
    omega
  have hm:m=t*(k+1)+r:=by
    have h:=Nat.div_add_mod m (k+1)
    change (k+1)*t+r=m at h
    rw [mul_comm] at h
    exact h.symm
  have hlo:=connected_nonzero_residue_cost B P hk ht hr hrk hm
    (fun _ _=>hs _ _) (fun _=>hl _) (fun _ _ h=>hAQ _ _ h) (fun _ _=>hQsym _ _) hPd (fun _=>hQloop _)
    (comp_cover A hs hl Q hcover C) (comp_connected A hs hl C)
  change m≤(edgeSet B).card ∧ 2*(t+((edgeSet B).card-m))≥k at hlo
  change (k+1)/2≤(edgeSet B).card+t-m
  omega
#print axioms original_global_rigidity_cost_lower
end ShapeReduction
