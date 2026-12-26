import WindowWingFrame
import RegularRelationExists
open Finset Classical
namespace ShapeReduction
def splitRelation {p:ℕ} (L R:Fin p→Fin p→Prop) (cross:Bool):
 Fin p⊕Fin p→Fin p⊕Fin p→Prop
 | .inl x,.inl y=>L x y
 | .inr x,.inr y=>R x y
 | .inl x,.inr y=>cross=true∧x=y
 | .inr x,.inl y=>cross=true∧x=y
theorem split_relation_degrees {p a b:ℕ} (cross:Bool)
 (L R:Fin p→Fin p→Prop)
 (hL:∀ x,(univ.filter (L x)).card=a)
 (hR:∀ x,(univ.filter (R x)).card=b):
 (∀ x,(univ.filter (splitRelation L R cross (.inl x))).card=a+(if cross then 1 else 0))∧
 (∀ x,(univ.filter (splitRelation L R cross (.inr x))).card=b+(if cross then 1 else 0)):=by
  classical
  have hcross (x:Fin p):(univ.filter (fun y:Fin p=>cross=true∧x=y)).card=if cross then 1 else 0:=by
    cases cross
    · have he:(univ.filter (fun y:Fin p=>false=true∧x=y))=∅:=by ext y; simp
      rw [he,card_empty]
      rfl
    · have he:(univ.filter (fun y:Fin p=>true=true∧x=y))={x}:=by ext y; simp [eq_comm]
      rw [he,card_singleton]
      rfl
  constructor
  · intro x
    rw [filter_sum_card]
    have hh:=hcross x
    convert congrArg₂ (·+·) (hL x) hh using 1
    congr 2
    ext y
    rw [mem_filter,mem_filter]
    rfl
  · intro x
    rw [filter_sum_card]
    have hh:=hcross x
    have hsum:=congrArg₂ (·+·) hh (hR x)
    rw [add_comm (if cross then 1 else 0) b] at hsum
    convert hsum using 1
    congr 2
    ext y
    rw [mem_filter,mem_filter]
    rfl
theorem split_even_unequal_degrees (p a:ℕ) (_hp:2≤p) (hp2:p%2=0) (ha:a<p):
 ∃ S:(Fin p⊕Fin p)→(Fin p⊕Fin p)→Prop,
 (∀ x y,S x y↔S y x) ∧ (∀ x,¬S x x) ∧
 (∀ x,(univ.filter (S (.inl x))).card=a) ∧
 (∀ x,(univ.filter (S (.inr x))).card=a+1):=by
  classical
  have hpar (b:ℕ):(p*b)%2=0:=by rw [Nat.mul_mod,hp2,zero_mul]; decide
  by_cases he:a+1<p
  · obtain ⟨L,hLs,hLl,hLd⟩:=regular_relation_exists p a ha (hpar a)
    obtain ⟨R,hRs,hRl,hRd⟩:=regular_relation_exists p (a+1) he (hpar (a+1))
    have hdeg:=split_relation_degrees false L R hLd hRd
    exact ⟨splitRelation L R false,by rintro (x|x) (y|y) <;> simp [splitRelation,hLs,hRs],by rintro (x|x) <;> simp [splitRelation,hLl,hRl],by simpa using hdeg.1,by simpa using hdeg.2⟩
  · obtain ⟨L,hLs,hLl,hLd⟩:=regular_relation_exists p (a-1) (by omega) (hpar (a-1))
    obtain ⟨R,hRs,hRl,hRd⟩:=regular_relation_exists p a ha (hpar a)
    have hdeg:=split_relation_degrees true L R hLd hRd
    refine ⟨splitRelation L R true,by rintro (x|x) (y|y) <;> simp [splitRelation,hLs,hRs,eq_comm],by rintro (x|x) <;> simp [splitRelation,hLl,hRl],?_,?_⟩
    · intro x
      have hh:=hdeg.1 x
      change _=a-1+1 at hh
      exact hh.trans (by omega)
    · exact hdeg.2
#print axioms split_even_unequal_degrees
end ShapeReduction
