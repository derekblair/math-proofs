import MathProofs.DyadicRank.MomentSingleFeed

/-! Open one program array, reuse it at every screened prime, then
reconstruct all signed coordinates and write the dense answer. -/
noncomputable section
namespace DyadicRank.MomentSingle
open Batch (bits)
open Cache (readInts)
open Cache.Slots.Deferred.Direct (sendProfile sendProfile_spec sendFee outputBits)
open Sieve Sieve.Pinned Tape.Ram
variable {n p : ℕ}

def recover (L M : ℕ) (f : Expr n p) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let b := primeWidth (WordSieve.bound n M p)
  let z := start n L p b
  let y := recoverFeed PrimeTable.framedTree M (feed L b M f w) z.1 old
  (y.1,z.2+y.2)

def limit (n L M p : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  let a := width n L p
  let d := bits (L+1)
  opening L b a d + feedLimit PrimeTable.framedTree n M p (setup n L p b a d)
    (coordinateFee b a (bits M))

set_option maxHeartbeats 800000 in
theorem recover_spec (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (L M : ℕ) (f : Expr n p) (ha : Agrees f N) (hs : SimpleFormula f) (hl : f.size ≤ L)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := recover L M f w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ limit n L M p := by
  let b := primeWidth (WordSieve.bound n M p)
  obtain ⟨hz,hc⟩ := start_spec n L p b
  obtain ⟨he,hy⟩ := recoverFeed_spec PrimeTable.framedTree o N hn M w hm hw old
    (ok := fun m : Bank n L p b => m.size = L+1)
    (u := (start n L p b).1) hz (feed_good (b := b) ha hs hl w hw)
  exact ⟨he,Nat.add_le_add hc.le hy⟩

def writeProgram (L M : ℕ) (f : Expr n p) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (recover L M f w old)

def charge (n L M p : ℕ) :=
  limit n L M p + sendFee (outputBits n M p+1) ((2+p)*n)

set_option maxHeartbeats 800000 in
theorem write_spec (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (L M : ℕ) (f : Expr n p) (ha : Agrees f N) (hs : SimpleFormula f) (hl : f.size ≤ L)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := writeProgram L M f w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ charge n L M p :=
  sendProfile_spec o N hn w hm hw (recover L M f w old) 0 (limit n L M p)
    (recover_spec o N hn L M f ha hs hl w hm hw old)

end DyadicRank.MomentSingle
