import MathProofs.DyadicRank.StoredChoiceDelivery
import MathProofs.DyadicRank.StoredLayerSigned
import MathProofs.DyadicRank.StoredReserveRun
import MathProofs.DyadicRank.StoredEdgeImage

/-! One controller transition, one digit transfer, or one complete
replay and n scans of the postfix lists. Only the data bits of the
workspace are charged here. The selected independent builder has
the extra field allowance proved in StoredLayer.selected_spec. -/
noncomputable section
namespace DyadicRank.StoredEdge
open Batch (bits)
open StoredChoice (Rates bill edges)
open StoredLayer (withField share)
open MomentLocal (quota)

def links (p : ℕ) := 2*p-2

def temporary (p : ℕ) := p*bits p + (2*p+links p)*bits (links p)

def rates (n p : ℕ) : Rates :=
  ⟨1,bits p,p*bits p + (10*p+2*p*n)*bits (links p)⟩

theorem replay_le (n p m : ℕ) (h : m ≤ p) :
    p*bits p + (6*p+4*m+2*p*n)*bits (links p) ≤ (rates n p).leaf :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 6*p+4*m+2*p*n ≤ 10*p+2*p*n)) _

theorem budget_le (n p L : ℕ) :
    bill (withField (rates n p) p L) p ≤
      (3*edges p+1) + 2*edges p*bits p + p.factorial*(rates n p).leaf +
        5*L*(2*bits (share p L)+7) := by
  refine (StoredLayer.bill_le _ _ _).trans_eq ?_
  rw [StoredChoice.bill_eq]
  simp only [rates,Nat.mul_one]

def schedule (n e p r M : ℕ) :=
  let b := StoredFast.oddBits 2 (WordSieve.bound n M p)
  withField (rates n p) p (quota n e r p * StoredNet.coefficient n p b)

def space (n e p r M : ℕ) :=
  max (StoredLinked.footprint (StoredLinked.width n e) n e) (StoredArena.room n e p r M)

theorem saved (n e p r M : ℕ) :
    let U := StoredLinked.footprint (StoredLinked.width n e) n e
    let H := StoredArena.room n e p r M
    space n e p r M + min U H = U+H := by
  intro U H
  change max U H + min U H = U+H
  omega

end DyadicRank.StoredEdge
