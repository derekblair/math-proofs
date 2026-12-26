import GlobalTwoStrongAux
import TwoFactorLargeBridge
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem original_global_two_residue_strong (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k q:ℕ}
    (hk:12≤k) (hn:n=q*(k+1)+2)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    n+(k-2)≤(edgeSet A).card+q := by
  have horder:∀ m e:ℕ,m=k+1+2→GoodSeed k m e→2*m≤e+6 := by
    intro m e hm h
    obtain ⟨B,P,hsB,hlB,hPs,hPl,hPd,hBP,hPc,he⟩:=h
    have hlo:=original_twoFactor_large_lower B P hk hm hsB hlB hBP hPs hPd hPl hPc
    rw [he] at hlo
    exact hlo
  exact original_global_two_residue_strong_aux A Q (by omega) hn horder hs hl hAQ hQsym hQdeg hQloop hcover
#print axioms original_global_two_residue_strong
end ShapeReduction
