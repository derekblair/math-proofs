import WindowPackBlocks
open Finset Classical
namespace ShapeReduction
def liftRelation {V W:Type*} (f:V↪W) (P:V→V→Prop) (x y:W):Prop:=
 ∃ u v,f u=x∧f v=y∧P u v
theorem liftRelation_degree {V W:Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
 (f:V↪W) (P:V→V→Prop) (u:V):
 (univ.filter (liftRelation f P (f u))).card=(univ.filter (P u)).card:=by
  classical
  have hEq:univ.filter (liftRelation f P (f u))=(univ.filter (P u)).map f:=by
    ext y
    constructor
    · intro hy
      obtain ⟨a,b,ha,hb,h⟩:=(mem_filter.mp hy).2
      have he:a=u:=f.injective ha
      exact mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,he ▸ h⟩,hb⟩
    · intro hy
      obtain ⟨b,hb,he⟩:=mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _,u,b,rfl,he,(mem_filter.mp hb).2⟩
  rw [hEq,card_map]
theorem liftRelation_degree_outside {V W:Type*} [Fintype W] [DecidableEq W]
 (f:V↪W) (P:V→V→Prop) (x:W) (hx:∀ u,f u≠x):
 (univ.filter (liftRelation f P x)).card=0:=by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨u,v,hu,hv,h⟩:=(mem_filter.mp hy).2
  exact hx u hu
theorem liftRelation_symm {V W:Type*} (f:V↪W) (P:V→V→Prop) (hs:∀ u v,P u v↔P v u):
 ∀ x y,liftRelation f P x y↔liftRelation f P y x:=by
  intro x y
  constructor <;> rintro ⟨u,v,hu,hv,h⟩ <;> exact ⟨v,u,hv,hu,(hs u v).mp h⟩
theorem liftRelation_loopless {V W:Type*} (f:V↪W) (P:V→V→Prop) (hl:∀ u,¬P u u):
 ∀ x,¬liftRelation f P x x:=by
  rintro x ⟨u,v,hu,hv,h⟩
  have he:u=v:=f.injective (hu.trans hv.symm)
  exact hl v (he ▸ h)
#print axioms liftRelation_degree
#print axioms liftRelation_degree_outside
end ShapeReduction
