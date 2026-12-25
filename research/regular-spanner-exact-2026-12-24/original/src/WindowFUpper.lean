import WindowFLayout
open HubEndpointCheck
open Finset Classical
namespace ShapeReduction
theorem nonhub_embedding {V:Type*} [Fintype V] (d:ℕ) (h:Fintype.card V≤d-1):
 ∃ f:V↪Fin d,∀ x,(f x).val≠0:=by
  classical
  let E:=Fintype.equivFin V
  let g:Fin (Fintype.card V)↪Fin d:=⟨fun x=>⟨x.val+1,by have :=x.isLt; omega⟩,by
    intro x y he
    apply Fin.ext
    have hh:=congrArg Fin.val he
    change x.val+1=y.val+1 at hh
    omega⟩
  exact ⟨E.toEmbedding.trans g,by intro x; change (E x).val+1≠0; omega⟩
theorem window_stripF_candidate (d p δ q:ℕ) (hp:3≤p) (hδ:2≤δ) (hδp:δ≤p-3)
 (hj:d+1-p=3*p+δ) (hpd:p≤d+1) (hpar:(d*p)%2=0) (hq:1≤q):
 let β:=beta p (p+δ)
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+(d+1-p-1+β))) := by
  classical
  let β:=beta p (p+δ)
  let s:=2*p+δ-β-1
  let h:=δ+1-2*β
  let w:=β*s+β-(p+β)*h
  have hdp:d+2=4*p+δ+1:=by omega
  have hpar':(p*(δ+1))%2=0:=by
    have hh:(d+2)*p=(4*p+δ+1)*p:=by rw [hdp]
    have he:(d+2)*p=d*p+2*p:=by ring
    have hf:(4*p+δ+1)*p=4*(p*p)+p*(δ+1):=by ring
    rw [he,hf] at hh
    omega
  have hn:=stripF_numeric p δ hp hδ hδp hpar'
  change 1≤β ∧ 2*β≤δ ∧ 1≤s ∧ 1≤h ∧ β*s+β≥(p+β)*h ∧ w%2=0 ∧ w≤2*s-2 ∧ (β=1→w≤s) at hn
  obtain ⟨hβ,hβ2,hs,hh,hbal,hw,hbound,hsmall⟩:=hn
  have hc:β*s+β=(p+β)*h+w:=by dsimp [w]; omega
  obtain ⟨Q,hQs,hQl,hQS,hQY,hQX,hSup⟩:=stripF_correction_supported p β s h w (by omega) hβ hs hw hbound hsmall hc
  have hLcard:Fintype.card (Option (Fin β)⊕Fin s)≤d-1:=by simp; dsimp [s]; omega
  have hNcard:Fintype.card (Fin (p+β)⊕Fin β)≤d-1:=by simp; omega
  obtain ⟨L,hL⟩:=nonhub_embedding (V:=Option (Fin β)⊕Fin s) d hLcard
  obtain ⟨N,hN⟩:=nonhub_embedding (V:=Fin (p+β)⊕Fin β) d hNcard
  have hQX' (x:Fin (p+β)):(univ.filter (Q (.inr x))).card=s+1-p:=by
    rw [hQX]
    dsimp [s,h]
    omega
  have hres:=window_betaF_layout (d:=d) (p:=p) (β:=β) (s:=s) (a:=p+β)
    (by omega) (by omega) hpd rfl (by dsimp [s]; omega) (by dsimp [s]; omega)
    L N hL hN Q hQs hQl hSup hQS hQY hQX'
  have he:s+(p+β)+β=d+1-p-1+β:=by dsimp [s]; omega
  rw [he] at hres
  exact window_seed_extend (by omega) (by omega) hq hres
theorem window_stripF_upper (d p q:ℕ) (hp:3≤p) (hj:3*p+2≤d+1-p) (hj2:d+1-p≤4*p-3)
 (hpd:p≤d+1) (hpar:(d*p)%2=0) (hq:1≤q)
 (hF:strip p (d+1-p)=beta p (d+1-p-2*p)):
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+sFor d p)):=by
  rw [sFor_strip d p hp (by omega) hj2,hF]
  have he:p+(d+1-p-3*p)=d+1-p-2*p:=by omega
  have h:=window_stripF_candidate d p (d+1-p-3*p) q hp (by omega) (by omega) (by omega) hpd hpar hq
  simpa only [he] using h
#print axioms window_stripF_upper
end ShapeReduction
