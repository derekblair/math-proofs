import MathProofs.DyadicRank.MomentWireFeed
import MathProofs.DyadicRank.MomentEmitRecovery

/-! No logical array of halt records is supplied or constructed.
Keep the old opening allowance in the upper bound for comparison. -/
noncomputable section
namespace DyadicRank.MomentWire
open Batch (bits)
open Cache (readInts)
open Cache.Slots.Deferred.Direct (sendProfile sendProfile_spec)
open Sieve Sieve.Pinned
open MomentSingle (Expr Agrees)
variable {n p K L : ℕ}

def space (n K L M p : ℕ) :=
  MomentEmit.footprint n K L p (primeWidth (WordSieve.bound n M p))

def overhead (n K L M p : ℕ) :=
  let B := WordSieve.bound n M p
  Radix.requests B * moves n K L p (primeWidth B)

def recover (K L M : ℕ) (f : Expr n p) (w : Rows n p) (s : Cells)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let b := primeWidth (WordSieve.bound n M p)
  recoverFeed PrimeTable.framedTree M (feed K L b M f w) s old

theorem feed_more (n M p H C X : ℕ) :
    feedLimit PrimeTable.framedTree n M p (H+X) C =
      feedLimit PrimeTable.framedTree n M p H C + Radix.requests (WordSieve.bound n M p)*X := by
  dsimp only [feedLimit,Radix.Joint.limit]
  ring

set_option maxHeartbeats 1000000 in
theorem recover_spec (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (f : Expr n p) (ha : Agrees f N) (hf : Tape.Ram.SimpleFormula f)
    (hp : f.peak ≤ K) (hk : K ≤ L) (hl : f.size ≤ L)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    {s : Cells} (hs : space n K L M p ≤ s.length)
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := recover K L M f w s old
    y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 ≤ MomentSingle.limit n L M p + overhead n K L M p := by
  let b := primeWidth (WordSieve.bound n M p)
  obtain ⟨he,hc⟩ := recoverFeed_spec PrimeTable.framedTree o N hn M w hm hw old
    (ok := fun t : Cells => space n K L M p ≤ t.length)
    (u := s) hs (feed_good (b := b) ha hf hp hk hl w hw)
  rw [feed_more] at hc
  refine ⟨he,hc.trans ?_⟩
  unfold MomentSingle.limit
  exact Nat.add_le_add_right (Nat.le_add_left _ _) _

def staged (K L M : ℕ) (f : Expr n p) (w : Rows n p) (s : Cells)
    (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (recover K L M f w s old)

set_option maxHeartbeats 1000000 in
theorem staged_spec (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (f : Expr n p) (ha : Agrees f N) (hf : Tape.Ram.SimpleFormula f)
    (hp : f.peak ≤ K) (hk : K ≤ L) (hl : f.size ≤ L)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    {s : Cells} (hs : space n K L M p ≤ s.length)
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := staged K L M f w s old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ MomentSingle.charge n L M p + overhead n K L M p := by
  obtain ⟨ht,hu⟩ := recover_spec o N hn M f ha hf hp hk hl w hm hw hs old
  obtain ⟨he,hy,hc⟩ := sendProfile_spec o N hn w hm hw (recover K L M f w s old)
    0 (MomentSingle.limit n L M p + overhead n K L M p)
    ⟨ht,(Nat.add_zero _).trans_le hu⟩
  exact ⟨he,hy,((Nat.add_zero _).symm.trans_le hc).trans_eq (Nat.add_right_comm _ _ _)⟩

end DyadicRank.MomentWire
