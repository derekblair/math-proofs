import MathProofs.DyadicRank.StoredNetMomentExchange
import MathProofs.DyadicRank.StoredNetGridPorts

/-! One rectangular pair of feature arrays per shore. Every port
refers to the original weight file or the shared coordinate bank. -/
noncomputable section
namespace DyadicRank.StoredNet.Moment
open Tape (Formula)
open Tape.Formula (value)
open StoredBuild (Small leaf_small mulAll mulAll_small mulAll_eq)
variable {I K : Type} [CommRing K] {p R k l m : ℕ}

def monomial (a : Fin k → Fin p) (f : Fin p → Fin R → I)
    (i : Fin (R^k)) : Formula I :=
  mulAll fun r => .leaf (f (a r) (digits i r))

theorem monomial_small (a : Fin k → Fin p) (f : Fin p → Fin R → I) (i : Fin (R^k)) :
    Small (1+k*3) (monomial a f i) :=
  mulAll_small _ fun _ => leaf_small _

theorem monomial_eval (v : I → K) (a : Fin k → Fin p) (f : Fin p → Fin R → I)
    (i : Fin (R^k)) :
    value v (monomial a f i) = feature a (fun r j => v (f r j)) i := by
  rw [monomial,mulAll_eq]
  rfl

def ports (h : k+l = p) (u : Fin m → I) (f : Fin m → Fin p → Fin R → I) :
    GridInput (R^k) m (R^l) → Formula I
  | .inl (i,x) => .node true (.leaf (u x)) (monomial (front h) (f x) i)
  | .inr (x,j) => monomial (back h) (f x) j

theorem ports_small (h : k+l = p) (u : Fin m → I) (f : Fin m → Fin p → Fin R → I)
    (z : GridInput (R^k) m (R^l)) : Small (3*p+6) (ports h u f z) := by
  rcases z with ⟨i,x⟩ | ⟨x,j⟩
  · have ht := Small.times (leaf_small (u x)) (monomial_small (front h) (f x) i)
    exact ⟨ht.1,ht.2.trans (by omega)⟩
  · have ht := monomial_small (back h) (f x) j
    exact ⟨ht.1,ht.2.trans (by omega)⟩

end DyadicRank.StoredNet.Moment
