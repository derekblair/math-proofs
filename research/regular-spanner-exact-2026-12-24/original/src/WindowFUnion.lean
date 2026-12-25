import WindowFSupported
open Finset Classical
namespace ShapeReduction
theorem lift_union_degree {U V W:Type*} [Fintype U] [Fintype V] [Fintype W] [DecidableEq U] [DecidableEq V] [DecidableEq W]
 (f:U↪W) (g:V↪W) (P:U→U→Prop) (Q:V→V→Prop) (hdis:∀ u v,f u≠g v) (x:W):
 (univ.filter (fun y=>liftRelation f P x y∨liftRelation g Q x y)).card=
 (univ.filter (liftRelation f P x)).card+(univ.filter (liftRelation g Q x)).card:=by
  classical
  have he:univ.filter (fun y=>liftRelation f P x y∨liftRelation g Q x y)=
      (univ.filter (liftRelation f P x))∪(univ.filter (liftRelation g Q x)):=by ext y; simp
  have hd:Disjoint (univ.filter (liftRelation f P x)) (univ.filter (liftRelation g Q x)):=by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨u,u',hu,hu',hp⟩:=(mem_filter.mp hy).2
    obtain ⟨v,v',hv,hv',hq⟩:=(mem_filter.mp hz).2
    exact hdis u v (hu.trans hv.symm)
  rw [he,card_union_of_disjoint hd]
def optionStar {n:ℕ}:Option (Fin n)→Option (Fin n)→Prop
 | none,some _=>True
 | some _,none=>True
 | _,_=>False
theorem optionStar_deg_none (n:ℕ):(univ.filter (optionStar (n:=n) none)).card=n:=by
  classical
  let f:Fin n↪Option (Fin n):=⟨some,Option.some_injective _⟩
  have he:univ.filter (optionStar (n:=n) none)=univ.map f:=by
    ext x
    cases x <;> simp [optionStar,f]
  rw [he,card_map,card_univ,Fintype.card_fin]
theorem optionStar_deg_some {n:ℕ} (x:Fin n):(univ.filter (optionStar (some x))).card=1:=by
  classical
  have he:univ.filter (optionStar (some x))={none}:=by ext y; cases y <;> simp [optionStar]
  rw [he,card_singleton]
#print axioms lift_union_degree
#print axioms optionStar_deg_none
#print axioms optionStar_deg_some
end ShapeReduction
