import MathProofs.DyadicRank.StoredHeadDecision
import MathProofs.DyadicRank.StoredHeadFactors
import MathProofs.DyadicRank.StoredNetRectangle

/-! Give the word decision to the generator itself. A tie uses
the grid construction. The first addition also supplies the
inherited count for the child. -/
noncomputable section
namespace DyadicRank.StoredHead
open Finset
open StoredCut (span)
open StoredJet (Site)
open StoredBuild (Col bank direct)
open StoredNet (table scalar moments)
variable {n p D k i : ℕ}

theorem count_le (I : Type) (A b q : ℕ)
    (d : Sieve.Pinned.Discovery.Bitmap.Slab.Bank) (P : Route.Panel n) (s : Finset (Fin n)) :
    (factors I A b q d P s).length ≤ n := by
  rw [factors,List.length_map,StoredPivot.order_length,Fintype.card_coe]
  exact (card_le_univ _).trans ((Fintype.card_coe s).le.trans
    ((card_le_univ s).trans (Fintype.card_fin n).le))

def rectangle (D b q : ℕ) [Fact q.Prime] (s t : Finset (Fin n))
    (a : Fin p → Col n (Site n p)) (k i : ℕ) :=
  let R := span k i
  let z := decideBody (precision n p D) p s.card t.card k i
  let body := if z.2.1 then scalar (direct s t p p R) else moments q b s t p R (Nat.succ_pos _)
  ((table (bank s t R a)).bind body,z.1,z.2.2)

theorem rectangle_eq (b q : ℕ) [Fact q.Prime] (s t : Finset (Fin n))
    (a : Fin p → Col n (Site n p)) (hi : span k i ≤ D) :
    rectangle D b q s t a k i =
      (StoredNet.rectangle q b s t a (span k i) (Nat.succ_pos _),k+i,
        decisionFee (precision n p D) p) := by
  have hs := (card_le_univ s).trans (Fintype.card_fin n).le
  have ht := (card_le_univ t).trans (Fintype.card_fin n).le
  simp only [rectangle,decideBody_eq p hs ht hi,decide_eq_true_eq,
    StoredNet.rectangle,StoredNet.body]

end DyadicRank.StoredHead
