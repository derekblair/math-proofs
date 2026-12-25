import WindowBlockCorrection
open Finset Classical
namespace ShapeReduction
theorem window_caseD_packing {d p c:ℕ} (hd:1≤d) (hp:1≤p) (hpd:p≤d+1) (_hc:1≤c)
 (α:Fin c→ℕ) (hcount:2*p*c+∑ i,α i=d+1-p)
 (hpack:c*p+∑ i,α i≤d-1)
 (hQ:∀ X:Fin c→Finset (Fin d),(∀ i,(X i).card=p)→
   (∀ i j,i≠j→Disjoint (X i) (X j))→
 ∃ Q:Fin d→Fin d→Prop,(∀ x y,Q x y↔Q y x)∧(∀ x,¬Q x x)∧
 (∀ x y,Q x y→(∃ i,x∈X i)∧(∃ i,y∈X i))∧
 (∀ i x,x∈X i→(univ.filter (Q x)).card=α i)):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+(d+1-p-c)):=by
  classical
  let zero:Fin d:=⟨0,by omega⟩
  let U:Finset (Fin d):=univ.erase zero
  have hU:U.card=d-1:=by simp [U,card_erase_of_mem (mem_univ _)]
  have hRpack:∑ i:Fin c,(p+α i)≤U.card:=by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id,hU]
    exact hpack
  have hXpack:∑ _i:Fin c,p≤U.card:=by
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id,hU]
    omega
  obtain ⟨R,hR,hRd⟩:=pack_finset_blocks (univ:Finset (Fin c)) (fun i=>p+α i) U hRpack
  obtain ⟨X,hX,hXd⟩:=pack_finset_blocks (univ:Finset (Fin c)) (fun _=>p) U hXpack
  have hRc (i:Fin c):(R i).card=p+α i:=(hR i (mem_univ _)).2
  have hXc (i:Fin c):(X i).card=p:=(hX i (mem_univ _)).2
  have hR0 (i:Fin c) (x:Fin d) (hx:x∈R i):x.val≠0:=by
    intro he
    exact (mem_erase.mp ((hR i (mem_univ _)).1 hx)).1 (Fin.ext he)
  have hX0 (i:Fin c) (x:Fin d) (hx:x∈X i):x.val≠0:=by
    intro he
    exact (mem_erase.mp ((hX i (mem_univ _)).1 hx)).1 (Fin.ext he)
  have hRR (i:Fin c):(R i).Nonempty:=card_pos.mp (by rw [hRc]; omega)
  let z (i:Fin c):Fin d:=Classical.choose (hRR i)
  have hz (i:Fin c):z i∈R i:=Classical.choose_spec (hRR i)
  have hRd' (i j:Fin c) (h:i≠j):Disjoint (R i) (R j):=hRd i (mem_univ _) j (mem_univ _) h
  have hXd' (i j:Fin c) (h:i≠j):Disjoint (X i) (X j):=hXd i (mem_univ _) j (mem_univ _) h
  have hcount':∑ i,((R i).card+(X i).card)=d+1-p:=by
    simp_rw [hRc,hXc]
    rw [sum_add_distrib,sum_add_distrib,sum_const]
    simp only [nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id]
    nlinarith only [hcount]
  obtain ⟨Q,hQs,hQl,hQsupp,hQdeg⟩:=hQ X hXc hXd'
  have hh:=window_caseD_from_correction hd hp hpd R X z α hz hR0 hX0 hRd' hXd' hRc hXc hcount' Q hQs hQl hQsupp hQdeg
  simpa using hh
#print axioms window_caseD_packing
end ShapeReduction
