import WindowG1Layout
open HubEndpointCheck
open Finset Classical
namespace ShapeReduction
theorem window_stripG1_candidate (d p q:ℕ) (hp:3≤p) (hpd:p≤d+1)
 (hj:d+1-p=3*p+1) (hq:1≤q):
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+(d+1-p))) :=by
  classical
  obtain ⟨Q,hQs,hQl,hQS,hQY,hQX,hSup⟩:=stripG1_correction p hp
  obtain ⟨L,hL⟩:=nonhub_embedding (V:=Option (Fin 1)⊕Fin (2*p-1)) d (by simp; omega)
  obtain ⟨N,hN⟩:=nonhub_embedding (V:=Fin (p+1)⊕Fin 1) d (by simp; omega)
  let s0:Fin (2*p-1):=⟨2*p-2,by omega⟩
  have hQS' (x:Fin (2*p-1)):(univ.filter (Q (.inl (.inl x)))).card=if x=s0 then 2 else 1:=by
    rw [hQS]
    have he:x=s0↔x.val=2*p-2:=⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
    simp only [he]
  have hh:=window_betaG1_layout (d:=d) (p:=p) (s:=2*p-1) (a:=p+1)
    (by omega) (by omega) hpd rfl (by omega) (by omega)
    L N hL hN Q hQs hQl hSup s0 hQS' hQY (by intro x; rw [hQX]; omega)
  have he:2*p-1+(p+1)+1=d+1-p:=by omega
  rw [he] at hh
  exact window_seed_extend (by omega) (by omega) hq hh
theorem window_stripG_upper (d p q:ℕ) (hp:3≤p) (hj:3*p≤d+1-p) (hj1:d+1-p≤3*p+1)
 (hj2:d+1-p≤4*p-3) (hpd:p≤d+1) (hpar:(d*p)%2=0) (hq:1≤q)
 (hG:strip p (d+1-p)=beta p (d+1-p-2*p)):
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+sFor d p)):=by
  rw [sFor_strip d p hp hj hj2,hG,beta_small_delta p (d+1-p-2*p) hp (by omega) (by omega) (by omega)]
  have he:d+1-p-1+1=d+1-p:=by omega
  rw [he]
  by_cases h:d+1-p=3*p
  · exact window_stripG0_candidate d p q hp hpd h hpar hq
  · exact window_stripG1_candidate d p q hp hpd (by omega) hq
theorem window_all_upper (d p q:ℕ) (hp:2≤p) (hpd:p≤d+1) (hj:1≤d+1-p)
 (hpar:(d*p)%2=0) (hq:1≤q):
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+sFor d p)):=by
  by_cases h:3≤p∧3*p≤d+1-p∧d+1-p≤4*p-3
  · obtain ⟨hp3,hj3,hj4⟩:=h
    rcases strip_attains p (d+1-p) hp3 hj3 hj4 with hβ|hα
    · by_cases hg:d+1-p≤3*p+1
      · exact window_stripG_upper d p q hp3 hj3 hg hj4 hpd hpar hq hβ
      · exact window_stripF_upper d p q hp3 (by omega) hj4 hpd hpar hq hβ
    · exact window_stripE_upper d p q hp3 hj3 hj4 hpd hpar hq hα
  · exact window_nonstrip_upper d p q hp hpd hj hpar hq h
#print axioms window_all_upper
end ShapeReduction
