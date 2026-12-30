import MathProofs.DyadicRank.MomentFastQuery
import MathProofs.DyadicRank.MomentScaleBudget

/-! Opening, input traffic and field work share a common host factor.
The number of requested primes includes the zero-radius case. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open MomentGrid (rankScale)

def openingRow (n b w a : ℕ) :=
  let B := MomentGrid.bits (side n) b
  liveFixed n B w a + liveLinear n B w a + 4*productUnit n B a

theorem traffic_rows (n b M m a : ℕ) :
    inputTraffic n b M m a ≤ (n+1)*inputTraffic 1 b M m a := by
  unfold inputTraffic
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2+m) (Nat.le_succ n))).trans_eq ?_
  rw [Nat.succ_eq_add_one]
  ring

def primeRow (n b w a M m u : ℕ) :=
  openingRow n b w a + inputTraffic 1 b M m a + u

theorem repeat_rows (n b w a r M m p : ℕ) {c u : ℕ} (hc : c ≤ (n+1)*u) :
    Radix.requests (WordSieve.bound n M m) *
      (rankScale r p * (openUnit n b w a + inputTraffic n b M m a + c)) ≤
    (n+1)*rankScale r p * (WordSieve.rounds n M m * primeRow n b w a M m u) := by
  have ho : openUnit n b w a ≤ (n+1)*openingRow n b w a := le_rfl
  have h := Nat.add_le_add (Nat.add_le_add ho (traffic_rows n b M m a)) hc
  refine (Nat.mul_le_mul (WordSieve.rounds_le n M m)
    (Nat.mul_le_mul_left (rankScale r p) h)).trans_eq ?_
  unfold primeRow
  ring

theorem tape_mono (b : ℕ) {k t : ℕ} (h : k ≤ t) :
    Radix.PrimeTape.fee b k ≤ Radix.PrimeTape.fee b t := by
  have hl : cursorWidth k ≤ cursorWidth t := Nat.clog_mono_right 2 (Nat.succ_le_succ h)
  simp only [Radix.PrimeTape.fee_eq]
  gcongr

end DyadicRank.Cache.Slots.Deferred.Direct
