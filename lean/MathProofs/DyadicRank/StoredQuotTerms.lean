import MathProofs.DyadicRank.StoredQuotWeights
import MathProofs.DyadicRank.StoredQuotBuckets

/-! The same middle compiler serves a class pair and a returning
walk. Only the two endpoint addresses change. -/
namespace DyadicRank.StoredQuot
open Finset Tape Tape.Formula Tape.Ram
open StoredJet (Site)
open StoredBind (Aux)
open MomentTwin (Maps)
open Sieve.Pinned (coefficient)
open Sieve.Pinned.Discovery (injectList injectList_spec)
variable {n p : ℕ} {R : Type} [CommRing R]

abbrev Wire (n p : ℕ) := Site n p ⊕ Aux n
abbrev Expr (n p : ℕ) := Formula (Wire n p)

def inputs (n p : ℕ) (i : Fin p) (a : Fin n) : Expr n p := .leaf (.inl (.inr i,a))

def piece (i j : Wire n p) (l : List (Fin n)) : Expr n p :=
  node true (node true (.leaf i) (.leaf j)) (injectList l p (inputs n p))

def extend (C : Maps n) (v : Site n p → R) : Wire n p → R :=
  Sum.elim v (fun a => value v (sums C p a))

theorem piece_value (C : Maps n) (v : Site n p → R) (i j : Wire n p)
    {l : List (Fin n)} {s : Finset (Fin n)} (hd : l.Nodup) (he : l.toFinset = s) :
    value (extend C v) (piece i j l) = extend C v i * extend C v j * middle v s := by
  change (extend C v i * extend C v j) * value (extend C v) (injectList l p (inputs n p)) = _
  rewrite [(injectList_spec l s hd he p (inputs n p)).eval (extend C v),value_inject]
  rfl

theorem piece_spec (i j : Wire n p) (l : List (Fin n)) (hd : l.Nodup) :
    SimpleFormula (piece i j l) ∧ (piece i j l).size+1 ≤ (l.length+1)*coefficient p := by
  have h := injectList_spec l l.toFinset hd rfl p (inputs n p)
  refine ⟨⟨⟨True.intro,True.intro⟩,h.literals
    (simple_inject _ _ _ (fun _ _ => True.intro))⟩,?_⟩
  have hs := size_inject l.toFinset p 2 (inputs n p) (fun _ _ => le_rfl)
  rw [List.toFinset_card_of_nodup hd] at hs
  simp only [piece,size,h.length,coefficient,Nat.mul_add]
  omega

end DyadicRank.StoredQuot
