import GlobalTwoAux
import AllOrderBridge
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem original_global_two_residue_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k q:ℕ}
    (hk:5≤k) (hn:n=q*(k+1)+2)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    n+(k-3)≤(edgeSet A).card+q := by
  have horder:∀ m e:ℕ,m=k+1+2→GoodSeed k m e→2*m≤e+7 := by
    intro m e hm h
    obtain ⟨B,P,hsB,hlB,hPs,hPl,hPd,hBP,hPc,he⟩:=h
    have hlo:=original_allOrder_lower B P (by decide : 1≤2) hm hsB hlB hBP hPs hPd hPl hPc
    rw [he] at hlo
    simpa using hlo
  exact original_global_two_residue_lower_aux A Q hk hn horder hs hl hAQ hQsym hQdeg hQloop hcover
#print axioms original_global_two_residue_lower
end ShapeReduction
