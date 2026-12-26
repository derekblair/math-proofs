import WindowCNumeric
open Finset Classical HubEndpointCheck
namespace ShapeReduction
theorem window_caseC_seed (d p:ℕ) (hp:2≤p) (hj:1≤d+1-p) (hj2:d+1-p≤2*p)
 (hpar:(p*(d+1-p))%2=0):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+(cr (2*p*(d+1-p))-1)) := by
  classical
  let M:=cr (2*p*(d+1-p))
  let r:=M/2
  let s:=(M+1)/2
  let l:=(2*r*s-p*(d+1-p))/2
  have hh:=window_caseC_numbers d p hp hj hj2 hpar
  change 1≤r ∧ 1≤s ∧ r≤p ∧ s≤p ∧ r≤d-1 ∧ s≤d-1 ∧ r+s=M ∧ 2*l≤r+s-1 ∧ 2*r*s=p*(d+1-p)+2*l at hh
  obtain ⟨hr,hs,hrp,hsp,hrd,hsd,hrs,hl,hbal⟩:=hh
  let zero:Fin d:=⟨0,by omega⟩
  let W:Finset (Fin d):=univ.erase zero
  have hW:W.card=d-1:=by simp [W,card_erase_of_mem (mem_univ _)]
  obtain ⟨R,hRW,hRc⟩:=exists_subset_card_eq (show r≤W.card from by omega)
  obtain ⟨X,hXW,hXc⟩:=exists_subset_card_eq (show s≤W.card from by omega)
  obtain ⟨z,hz⟩:=card_pos.mp (show 0<R.card from by omega)
  have hW0 (x:Fin d) (hx:x∈W):x.val≠0:=by
    intro h
    exact (mem_erase.mp hx).1 (Fin.ext h)
  have hR0:∀ x∈R,x.val≠0:=fun x hx=>hW0 x (hRW hx)
  have hX0:∀ x∈X,x.val≠0:=fun x hx=>hW0 x (hXW hx)
  have hres:=window_star_with_matching (d:=d) (p:=p) (by omega) (by omega) (by omega)
    R X z hz hR0 hX0 (by omega) (by omega) (by omega) (by omega) l (by omega)
    (by rw [hRc,hXc]; simpa only [Nat.mul_comm (d+1-p) p] using hbal)
  rw [hRc,hXc,hrs] at hres
  exact hres
#print axioms window_caseC_seed
end ShapeReduction
