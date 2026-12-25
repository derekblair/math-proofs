import WindowWingFrame
open Finset Classical
namespace ShapeReduction
def multiStar {W I:Type*} (U:I→Finset W) (z:I→W) (x y:W):Prop:=
 ∃ i, selectedStar (U i) (z i) x y
theorem multiStar_sum {W I:Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
 (U:I→Finset W) (z:I→W) (hz:∀ i,z i∈U i)
 (hdis:∀ i j,i≠j→Disjoint (U i) (U j)):
 ∑ x:W,(univ.filter (multiStar U z x)).card=2*∑ i,(U i).card-2*Fintype.card I:=by
  classical
  have hf (x:W):univ.filter (multiStar U z x)=(univ:Finset I).biUnion (fun i=>univ.filter (selectedStar (U i) (z i) x)):=by
    ext y
    simp [multiStar]
  have hcard (x:W):(univ.filter (multiStar U z x)).card=∑ i,(univ.filter (selectedStar (U i) (z i) x)).card:=by
    rw [hf,card_biUnion]
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro y hy hy'
    have h1:=(mem_filter.mp hy).2
    have h2:=(mem_filter.mp hy').2
    exact disjoint_left.mp (hdis i j hne) h1.2.1 h2.2.1
  simp_rw [hcard]
  rw [sum_comm]
  simp_rw [fun i=>selectedStarDegreeSum (U i) (z i) (hz i)]
  rw [←mul_sum]
  have hsum:∑ i,((U i).card-1)=(∑ i,(U i).card)-Fintype.card I:=by
    have hh:∑ i,((U i).card-1+1)=∑ i,(U i).card:=by
      apply sum_congr rfl
      intro i _
      exact Nat.sub_add_cancel (card_pos.mpr ⟨z i,hz i⟩)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ] at hh
    omega
  rw [hsum,Nat.mul_sub]
#print axioms multiStar_sum
end ShapeReduction
