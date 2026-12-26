import GlobalLowAux
import AllOrderBridge
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem original_global_low_residue_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k r q:ℕ}
    (hk:5≤k) (hr:1≤r) (hrk:r≤k) (hr2:r≠2) (hn:n=q*(k+1)+r)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    n+(if r=1 then k-3 else k-r)≤(edgeSet A).card+q := by
  have horder:∀ m e:ℕ,m=k+1+r→GoodSeed k m e→2*m≤e+max (r+5) (2*r+2) := by
    intro m e hm h
    obtain ⟨B,P,hsB,hlB,hPs,hPl,hPd,hBP,hPc,he⟩:=h
    have hlo:=original_allOrder_lower B P hr hm hsB hlB hBP hPs hPd hPl hPc
    rw [he] at hlo
    exact hlo
  exact original_global_low_residue_lower_aux A Q hk hr hrk hr2 hn horder hs hl hAQ hQsym hQdeg hQloop hcover
#print axioms original_global_low_residue_lower
end ShapeReduction
