import WindowStarCompletion
import MatchingRelationSubset
open Finset Classical
namespace ShapeReduction
theorem window_star_with_matching {d p:ℕ} (hd:1≤d) (hp:1≤p) (hpd:p≤d+1)
 (R X:Finset (Fin d)) (z:Fin d) (hz:z∈R)
 (hR0:∀ x∈R,x.val≠0) (hX0:∀ x∈X,x.val≠0)
 (hR:1≤R.card) (hX:1≤X.card) (hRp:R.card≤p) (hXp:X.card≤p)
 (l:ℕ) (hl:2*l≤R.card+X.card-1)
 (hbal:2*R.card*X.card=(d+1-p)*p+2*l):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+(R.card+X.card-1)) := by
  classical
  let W:=Fin d⊕Fin d
  let U:Finset W:=(R.disjSum X).erase (.inl z)
  have hU:U.card=R.card+X.card-1:=by
    dsimp [U]
    rw [card_erase_of_mem (inl_mem_disjSum.mpr hz),card_disjSum]
  obtain ⟨T,hTU,hTc,S,hSs,hSl,hSsupp,hSdeg⟩:=matching_relation_on_subset U l (by omega)
  have hdeg (x:W):(univ.filter (S x)).card≤wingShort R X x:=by
    rw [hSdeg]
    by_cases hx:x∈T
    · have hu:=hTU hx
      have hw: x∈R.disjSum X:=(mem_erase.mp hu).2
      rcases x with x|x
      · have hr:=inl_mem_disjSum.mp hw
        simpa [hx,wingShort,hr] using hX
      · have hx':=inr_mem_disjSum.mp hw
        simpa [hx,wingShort,hx'] using hR
    · simp [hx]
  have hShort (x:W):wingShort R X x≤p:=by
    rcases x with x|x
    · change (if x∈R then X.card else 0)≤p
      split_ifs <;> omega
    · change (if x∈X then R.card else 0)≤p
      split_ifs <;> omega
  have hShortsum:∑ x:W,wingShort R X x=2*R.card*X.card:=by
    rw [Fintype.sum_sum_type]
    simp only [wingShort]
    rw [←sum_filter,←sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,univ_inter,univ_inter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    simp only [Nat.cast_id]
    ring
  have hSum:∑ x:W,(univ.filter (S x)).card=2*l:=by
    simp_rw [hSdeg]
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,hTc]
    simp only [Nat.cast_id]
  let a:W→ℕ:=fun x=>wingShort R X x-(univ.filter (S x)).card
  have ha (x:W):a x≤p:=le_trans (Nat.sub_le _ _) (hShort x)
  have has:∑ x:W,a x=(d+1-p)*p:=by
    have hh:∑ x:W,(a x+(univ.filter (S x)).card)=∑ x:W,wingShort R X x:=by
      apply sum_congr rfl
      intro x _
      exact Nat.sub_add_cancel (hdeg x)
    rw [sum_add_distrib,hSum,hShortsum,hbal] at hh
    omega
  obtain ⟨B,hBdeg,hBcol⟩:=cyclic_bipartite_allocation_on a ha has
  exact window_star_of_completion hd hp hpd R X z hz hR0 hX0 S B hSs hSl
    (fun x y h=>⟨hTU (hSsupp x y h).1,hTU (hSsupp x y h).2⟩) hdeg hBdeg hBcol
#print axioms window_star_with_matching
end ShapeReduction
