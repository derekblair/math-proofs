import MathProofs.DyadicRank.MomentEmitFeed

/-! Reconstruct and copy every signed coordinate from the capped
sweeps. The old instruction-based charge still applies. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Batch (bits)
open Cache (readInts)
open Cache.Slots.Deferred.Direct (sendProfile sendProfile_spec)
open Sieve Sieve.Pinned
open Tape.Ram (SimpleFormula)
open MomentSingle (Expr Bank Agrees width opening)
variable {n p K L : ℕ}

def recover (K L M : ℕ) (f : Expr n p) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let b := primeWidth (WordSieve.bound n M p)
  let z := reserve n K L p b
  let y := recoverFeed PrimeTable.framedTree M (feed K L b M f w) z.1 old
  (y.1,z.2+y.2)

set_option maxHeartbeats 800000 in
theorem recover_spec (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (f : Expr n p) (ha : Agrees f N) (hs : SimpleFormula f)
    (hp : f.peak ≤ K) (hk : K ≤ L) (hl : f.size ≤ L)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := recover K L M f w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ MomentSingle.limit n L M p := by
  let b := primeWidth (WordSieve.bound n M p)
  obtain ⟨hz,hc⟩ := reserve_spec n K L p b
  obtain ⟨he,hy⟩ := recoverFeed_spec PrimeTable.framedTree o N hn M w hm hw old
    (ok := fun m : Bank n K p b => m.size = L+1)
    (u := (reserve n K L p b).1) hz (feed_good (b := b) ha hs hp hk hl w hw)
  have ho : opening L b (width n K p) (bits (L+1)) ≤ opening L b (width n L p) (bits (L+1)) :=
    MomentSingle.opening_mono L le_rfl (width_le n p hk) le_rfl
  exact ⟨he,Nat.add_le_add (hc.trans_le ho) hy⟩

def writeCapped (K L M : ℕ) (f : Expr n p) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (recover K L M f w old)

theorem writeCapped_spec (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (f : Expr n p) (ha : Agrees f N) (hs : SimpleFormula f)
    (hp : f.peak ≤ K) (hk : K ≤ L) (hl : f.size ≤ L)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := writeCapped K L M f w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ MomentSingle.charge n L M p :=
  sendProfile_spec o N hn w hm hw (recover K L M f w old) 0 (MomentSingle.limit n L M p)
    (recover_spec o N hn M f ha hs hp hk hl w hm hw old)

end DyadicRank.MomentEmit
