import WindowPathSum
import WindowNonstrip
open Finset Classical
namespace ShapeReduction
def oneBridge {p b:ℕ} (L:Fin p→Fin p→Prop) (R:Fin b→Fin b→Prop) (bridge:Bool)
 (u:Fin p) (v:Fin b):Fin p⊕Fin b→Fin p⊕Fin b→Prop
 | .inl x,.inl y=>L x y
 | .inr x,.inr y=>R x y
 | .inl x,.inr y=>bridge=true∧x=u∧y=v
 | .inr y,.inl x=>bridge=true∧x=u∧y=v
theorem oneBridge_degreeL {p b:ℕ} (L:Fin p→Fin p→Prop) (R:Fin b→Fin b→Prop) (bridge:Bool)
 (u x:Fin p) (v:Fin b):
 (univ.filter (oneBridge L R bridge u v (.inl x))).card=(univ.filter (L x)).card+(if bridge=true∧x=u then 1 else 0):=by
  classical
  rw [filter_sum_card]
  have he:(univ.filter (fun y:Fin b=>bridge=true∧x=u∧y=v)).card=if bridge=true∧x=u then 1 else 0:=by
    by_cases h:bridge=true∧x=u
    · have hh:univ.filter (fun y:Fin b=>bridge=true∧x=u∧y=v)={v}:=by ext y; simp [h.1,h.2]
      rw [hh,card_singleton,ite_eq_left h]
    · have hh:univ.filter (fun y:Fin b=>bridge=true∧x=u∧y=v)=∅:=by ext y; simp; tauto
      rw [hh,card_empty,ite_eq_right h]
  convert congrArg (fun n=>(univ.filter (L x)).card+n) he using 1
  congr 2
  ext y
  rw [mem_filter,mem_filter]
  rfl
theorem oneBridge_degreeR {p b:ℕ} (L:Fin p→Fin p→Prop) (R:Fin b→Fin b→Prop) (bridge:Bool)
 (u:Fin p) (v x:Fin b):
 (univ.filter (oneBridge L R bridge u v (.inr x))).card=(univ.filter (R x)).card+(if bridge=true∧x=v then 1 else 0):=by
  classical
  rw [filter_sum_card]
  have he:(univ.filter (fun y:Fin p=>bridge=true∧y=u∧x=v)).card=if bridge=true∧x=v then 1 else 0:=by
    by_cases h:bridge=true∧x=v
    · have hh:univ.filter (fun y:Fin p=>bridge=true∧y=u∧x=v)={u}:=by ext y; simp [h.1,h.2]
      rw [hh,card_singleton,ite_eq_left h]
    · have hh:univ.filter (fun y:Fin p=>bridge=true∧y=u∧x=v)=∅:=by ext y; simp; tauto
      rw [hh,card_empty,ite_eq_right h]
  have hh:=congrArg (fun n=>n+(univ.filter (R x)).card) he
  rw [add_comm (if bridge=true∧x=v then 1 else 0)] at hh
  convert hh using 1
  congr 2
  ext y
  rw [mem_filter,mem_filter]
  rfl
#print axioms oneBridge_degreeL
#print axioms oneBridge_degreeR
end ShapeReduction
