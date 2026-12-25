import WindowMultiRightMatch
open Finset Classical
namespace ShapeReduction
theorem window_matching_packing {d p c:ℕ} (hd:1≤d) (hp:1≤p) (hpd:p≤d+1)
 (a b:Fin c→ℕ) (ha:∀ i,1≤a i) (hap:∀ i,a i≤p) (hbp:∀ i,b i≤p)
 (hRa:∑ i,a i≤d-1) (hXb:∑ i,b i≤d-1)
 (i:Fin c) (l:ℕ) (hl:2*l≤b i)
 (hbal:2*(∑ j,a j*b j)=(d+1-p)*p+2*l):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+((∑ j,(a j+b j))-c)):=by
  classical
  let zero:Fin d:=⟨0,by omega⟩
  let U:Finset (Fin d):=univ.erase zero
  have hU:U.card=d-1:=by simp [U,card_erase_of_mem (mem_univ _)]
  obtain ⟨R,hR,hRd⟩:=pack_finset_blocks (univ:Finset (Fin c)) a U (by omega)
  obtain ⟨X,hX,hXd⟩:=pack_finset_blocks (univ:Finset (Fin c)) b U (by omega)
  have hRc (j:Fin c):(R j).card=a j:=(hR j (mem_univ _)).2
  have hXc (j:Fin c):(X j).card=b j:=(hX j (mem_univ _)).2
  have hR0 (j:Fin c) (x:Fin d) (hx:x∈R j):x.val≠0:=by
    intro he
    exact (mem_erase.mp ((hR j (mem_univ _)).1 hx)).1 (Fin.ext he)
  have hX0 (j:Fin c) (x:Fin d) (hx:x∈X j):x.val≠0:=by
    intro he
    exact (mem_erase.mp ((hX j (mem_univ _)).1 hx)).1 (Fin.ext he)
  have hRR (j:Fin c):(R j).Nonempty:=card_pos.mp (by rw [hRc]; exact ha j)
  let z (j:Fin c):Fin d:=Classical.choose (hRR j)
  have hz (j:Fin c):z j∈R j:=Classical.choose_spec (hRR j)
  have hRd' (j k:Fin c) (h:j≠k):Disjoint (R j) (R k):=hRd j (mem_univ _) k (mem_univ _) h
  have hXd' (j k:Fin c) (h:j≠k):Disjoint (X j) (X k):=hXd j (mem_univ _) k (mem_univ _) h
  have hres:=window_multistar_right_matching hd hp hpd R X z hz hR0 hX0 hRd' hXd'
    (fun j=>by rw [hRc]; exact hap j) (fun j=>by rw [hXc]; exact hbp j) i l (by rw [hXc]; exact hl)
    (by simp_rw [hRc,hXc]; exact hbal)
  simp_rw [hRc,hXc,Fintype.card_fin] at hres
  exact hres
#print axioms window_matching_packing
end ShapeReduction
