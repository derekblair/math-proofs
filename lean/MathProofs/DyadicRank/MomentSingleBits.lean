import MathProofs.DyadicRank.MomentSinglePrice

/-! The common price is affine in the vertex and instruction limits at
fixed widths. Only one signed recovery is required for all roles. -/
noncomputable section
namespace DyadicRank.MomentSingle
open Batch (bits)
open Cache (readInts)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (copyRate)
open Cache.Slots.Deferred.Direct (pinEach)
open Sieve Sieve.Pinned Tape.Ram
open MomentWidth (residue accumulator trials screening port dense)
variable {n p d : ℕ}

def gatePrice (h d u p : ℕ) :=
  let b := residue h u (bits p)
  let a := registerDigits h d p
  initRate b a (d+1) + trials h u p*(2*transfer a b + deliveredRate b a (d+1))

def vertexPrice (h d u p : ℕ) :=
  let b := residue h u (bits p)
  let a := registerDigits h d p
  let t := trials h u p
  let k := accumulator h u (bits p) p
  let l := port h p
  screening h u (bits p) p + t*(2*(2+p)*transfer a b) +
    (2+p)*(t*coordinateFee b a u + pinEach b k t + copyRate l l (t+1))

set_option maxHeartbeats 1000000 in
theorem price_eq (n L h d u p : ℕ) :
    price n L h d u p =
      L*gatePrice h d u p + n*vertexPrice h d u p + price 0 0 h d u p := by
  dsimp only [price,gatePrice,vertexPrice,opening,setup,slots,body,dense]
  ring

set_option maxHeartbeats 800000 in
theorem program_bound (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (L M : ℕ) (f : Expr n p) (ha : Agrees f N) (hs : SimpleFormula f) (hl : f.size ≤ L)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) (hd : bits L ≤ d) :
    let y := writeProgram L M f w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n L (bits n) d (bits M) p := by
  obtain ⟨he,hy,hc⟩ := write_spec o N hn L M f ha hs hl w hm hw old
  exact ⟨he,hy,hc.trans (charge_bound n L M p hd)⟩

theorem program_bits (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (L M : ℕ) (f : Expr n p) (ha : Agrees f N) (hs : SimpleFormula f) (hl : f.size ≤ L)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := writeProgram L M f w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n L (bits n) (bits L) (bits M) p :=
  program_bound o N hn L M f ha hs hl w hm hw old le_rfl

end DyadicRank.MomentSingle
