import WindowG0Correction
open HubEndpointCheck
open Finset Classical
namespace ShapeReduction
theorem beta_small_delta (p r:ℕ) (hp:3≤p) (hr:p≤r) (hr2:r≤p+1) (hr3:r≤2*p-3):
 beta p r=1:=by
  obtain ⟨hb,_,_,hmin⟩:=beta_spec hp hr3
  by_contra h
  have hh:B p r 1:=by
    unfold B
    have hnon:(0:ℤ)≤(p:ℤ)*(3+p-r):=mul_nonneg (by positivity) (by omega)
    norm_num
    nlinarith only [hnon]
  exact hmin 1 (by decide) (by omega) hh
theorem window_stripG0_candidate (d p q:ℕ) (hp:3≤p) (hpd:p≤d+1)
 (hj:d+1-p=3*p) (hpar:(d*p)%2=0) (hq:1≤q):
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+(d+1-p))) :=by
  classical
  have hp0:p%2=0:=by
    by_contra h
    have hp1:p%2=1:=by omega
    have hd:d%2=1:=by omega
    rw [Nat.mul_mod,hp1,hd] at hpar
    contradiction
  obtain ⟨Q,hQs,hQl,hQS,hQY,hQX,hSup⟩:=stripG0_correction p hp hp0
  obtain ⟨L,hL⟩:=nonhub_embedding (V:=Option (Fin 1)⊕Fin (2*p-2)) d (by simp; omega)
  obtain ⟨N,hN⟩:=nonhub_embedding (V:=Fin (p+1)⊕Fin 1) d (by simp; omega)
  have hh:=window_betaF_layout (d:=d) (p:=p) (β:=1) (s:=2*p-2) (a:=p+1)
    (by omega) (by omega) hpd rfl (by omega) (by omega)
    L N hL hN Q hQs hQl hSup hQS hQY (by intro x; rw [hQX]; omega)
  have he:2*p-2+(p+1)+1=d+1-p:=by omega
  rw [he] at hh
  exact window_seed_extend (by omega) (by omega) hq hh
#print axioms window_stripG0_candidate
end ShapeReduction
