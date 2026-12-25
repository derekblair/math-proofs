import WindowG1Correction
open Finset Classical
namespace ShapeReduction
def swapIncidence {W C:Type*} [DecidableEq W] [DecidableEq C]
 (U:Finset W) (u v:W) (c:C) (x:W) (y:C):Prop:=
 (x∈U∧¬(x=u∧y=c))∨(x=v∧y=c)
theorem swapIncidence_row {W C:Type*} [DecidableEq W] [DecidableEq C] [Fintype C]
 (U:Finset W) (u v:W) (c:C) (hu:u∈U) (hv:v∉U) (x:W):
 (univ.filter (swapIncidence U u v c x)).card=
 if x=u then Fintype.card C-1 else if x=v then 1 else if x∈U then Fintype.card C else 0:=by
  classical
  have huv:u≠v:=fun he=>hv (he ▸ hu)
  by_cases hxu:x=u
  · subst x
    have he:univ.filter (swapIncidence U u v c u)=univ.erase c:=by
      ext y
      simp [swapIncidence,hu,huv,ne_comm]
    rw [he,card_erase_of_mem (mem_univ _),card_univ,ite_eq_left rfl]
  · by_cases hxv:x=v
    · subst x
      have he:univ.filter (swapIncidence U u v c v)={c}:=by ext y; simp [swapIncidence,hv]
      rw [he,card_singleton,ite_eq_right hxu,ite_eq_left rfl]
    · by_cases h:x∈U
      · have he:univ.filter (swapIncidence U u v c x)=univ:=by ext y; simp [swapIncidence,h,hxu,hxv]
        rw [he,card_univ,ite_eq_right hxu,ite_eq_right hxv,ite_eq_left h]
      · have he:univ.filter (swapIncidence U u v c x)=∅:=by ext y; simp [swapIncidence,h,hxv]
        rw [he,card_empty,ite_eq_right hxu,ite_eq_right hxv,ite_eq_right h]
theorem swapIncidence_col {W C:Type*} [DecidableEq W] [DecidableEq C] [Fintype W]
 (U:Finset W) (u v:W) (c:C) (hu:u∈U) (hv:v∉U) (y:C):
 (univ.filter (fun x=>swapIncidence U u v c x y)).card=U.card:=by
  classical
  by_cases h:y=c
  · subst y
    have he:univ.filter (fun x=>swapIncidence U u v c x c)=insert v (U.erase u):=by
      ext x
      simp [swapIncidence,and_comm,or_comm]
    have hv':v∉U.erase u:=fun h=>hv (mem_erase.mp h).2
    rw [he,card_insert_of_notMem hv',card_erase_of_mem hu]
    have :=card_pos.mpr ⟨u,hu⟩
    omega
  · have he:univ.filter (fun x=>swapIncidence U u v c x y)=U:=by ext x; simp [swapIncidence,h]
    rw [he]
#print axioms swapIncidence_row
#print axioms swapIncidence_col
end ShapeReduction
