import WindowECorrection
import WindowLiftRelation
open Finset Classical
namespace ShapeReduction
theorem liftRelation_sum {V W:Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
 (f:V↪W) (P:V→V→Prop):
 ∑ x:W,(univ.filter (liftRelation f P x)).card=∑ u:V,(univ.filter (P u)).card:=by
  classical
  let U:Finset W:=univ.map f
  have hzero:∀ x∈(univ:Finset W),x∉U→(univ.filter (liftRelation f P x)).card=0:=by
    intro x _ hx
    exact liftRelation_degree_outside f P x (fun u hu=>hx (mem_map.mpr ⟨u,mem_univ _,hu⟩))
  have hsum:∑ x:W,(univ.filter (liftRelation f P x)).card=∑ x∈U,(univ.filter (liftRelation f P x)).card:=by
    symm
    exact sum_subset (subset_univ _) hzero
  rw [hsum]
  change ∑ x∈univ.map f,(univ.filter (liftRelation f P x)).card=_
  rw [sum_map]
  apply sum_congr rfl
  intro u _
  exact liftRelation_degree f P u
theorem stripE_degree_sum {p b m a:ℕ} (hm:m<b) (δ:Bool)
 (Q:(Fin p⊕Fin b)→(Fin p⊕Fin b)→Prop)
 (hL:∀ x,(univ.filter (Q (.inl x))).card=a)
 (hR:∀ x,(univ.filter (Q (.inr x))).card=(univ.filter (shortPath m x)).card+(if δ=true∧x.val=m then 1 else 0)):
 ∑ x,(univ.filter (Q x)).card=p*a+2*m+(if δ then 1 else 0):=by
  classical
  rw [Fintype.sum_sum_type]
  simp_rw [hL,hR]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id,shortPath_degree_sum hm,add_assoc]
  cases δ
  · simp
  · have he:(univ.filter (fun x:Fin b=>x.val=m))={⟨m,hm⟩}:=by
      ext y
      rw [mem_filter,mem_singleton]
      simp only [mem_univ,true_and]
      exact ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
    simp only [true_and]
    rw [←sum_filter,he,sum_const,card_singleton,nsmul_eq_mul,mul_one,Nat.cast_id]
    rfl
#print axioms liftRelation_sum
#print axioms stripE_degree_sum
end ShapeReduction
