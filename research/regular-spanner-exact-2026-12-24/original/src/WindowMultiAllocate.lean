import WindowBlockShortSum
open Finset Classical
namespace ShapeReduction
theorem window_multistar_allocate {d p:ℕ} {I:Type*} [Fintype I] [DecidableEq I]
 (hd:1≤d) (hp:1≤p) (hpd:p≤d+1)
 (R X:I→Finset (Fin d)) (z:I→Fin d)
 (hz:∀ i,z i∈R i) (hR0:∀ i x,x∈R i→x.val≠0) (hX0:∀ i x,x∈X i→x.val≠0)
 (hRd:∀ i j,i≠j→Disjoint (R i) (R j)) (hXd:∀ i j,i≠j→Disjoint (X i) (X j))
 (S:(Fin d⊕Fin d)→(Fin d⊕Fin d)→Prop)
 (hSs:∀ x y,S x y↔S y x) (hSl:∀ x,¬S x x)
 (hSn:∀ x y,S x y→wingNonhub x∧wingNonhub y)
 (hSB:∀ x y,S x y→¬blockBase R X x y)
 (hST:∀ x y,S x y→¬multiStar (fun i=>(R i).disjSum (X i)) (fun i=>Sum.inl (z i)) x y)
 (hSd:∀ x,(univ.filter (S x)).card≤blockShort R X x)
 (hSp:∀ x,blockShort R X x-(univ.filter (S x)).card≤p)
 (hSum:2*(∑ i,(R i).card*(X i).card)=(d+1-p)*p+∑ x,(univ.filter (S x)).card):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+((∑ i,((R i).card+(X i).card))-Fintype.card I)):=by
  classical
  let W:=Fin d⊕Fin d
  let a:W→ℕ:=fun x=>blockShort R X x-(univ.filter (S x)).card
  have ha:∑ x,a x=(d+1-p)*p:=by
    have hh:∑ x:W,(a x+(univ.filter (S x)).card)=∑ x:W,blockShort R X x:=by
      apply sum_congr rfl
      intro x _
      exact Nat.sub_add_cancel (hSd x)
    rw [sum_add_distrib,blockShort_sum R X hRd hXd,hSum] at hh
    exact Nat.add_right_cancel hh
  obtain ⟨B,hBdeg,hBcol⟩:=cyclic_bipartite_allocation_on a hSp ha
  have hBn:∀ x y,B x y→wingNonhub x:=by
    intro x y h
    by_contra hn
    have hz0:blockShort R X x=0:=by
      rcases x with x|x
      · exact blockShort_unselected_left R X x (fun i hi=>hn (hR0 i x hi))
      · exact blockShort_unselected_right R X x (fun i hi=>hn (hX0 i x hi))
    have hh:=hBdeg x
    change (univ.filter (B x)).card=blockShort R X x-(univ.filter (S x)).card at hh
    simp [hz0] at hh
    exact hh h
  exact window_multistar_completion hd hp hpd R X z hz hR0 hX0 hRd hXd S B hSs hSl hSn hSB hST hSd hBn hBdeg hBcol
#print axioms window_multistar_allocate
end ShapeReduction
