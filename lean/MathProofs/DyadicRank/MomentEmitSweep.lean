import MathProofs.DyadicRank.MomentEmitSpace

/-! Run the actual forward and reverse passes with scratch cap K.
Only the frame cursor uses the digits of L+1. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Batch (bits)
open Cache.Slots (transfer)
open Sieve.Pinned Tape.Ram
open MomentSingle (Expr Bank Agrees width slots body setup)
variable {n p b K L q : ℕ}

def sweep (L q : ℕ) (f : Expr n p) (x : Role p × Fin n → ℕ) (m : Bank n K p b) :=
  let z := prepareMinus b q
  let y := deliver q (bits (L+1)) z.1 f (beginRun x m)
  (y.1,z.2+y.2)

set_option maxHeartbeats 800000 in
theorem sweep_spec [Fact q.Prime] (hq : q ≤ 2^b) {N : Route.Input n} {f : Expr n p}
    (ha : Agrees f N) (hs : SimpleFormula f) (hp : f.peak ≤ K) (hl : f.size ≤ L)
    (x : Role p × Fin n → ZMod q) {m : Bank n K p b} (hm : m.size = L+1) :
    let z := sweep L q f (Tape.Words.regs x) m
    Ready (L+1) x ((circuit N p).all x).1 z.1 ∧ z.2 ≤ body L b (width n K p) (bits (L+1)) := by
  obtain ⟨hn,hc⟩ := prepareMinus_spec hq
  obtain ⟨hy,ht⟩ := deliver_spec hq hn (bits (L+1)) (Batch.lt_two_pow (L+1)) f hp
    (Nat.lt_succ_of_le hl) (simple_emit K f 0 hs) (beginRun_spec hq x (m := m) hm)
  rw [ha.scaled x] at hy
  exact ⟨hy,Nat.add_le_add hc.le (ht.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ hl) _))⟩

theorem setup_le (n p b d : ℕ) (hk : K ≤ L) :
    2*slots n K p*transfer (width n K p) b + body L b (width n K p) d ≤
      setup n L p b (width n L p) d := by
  refine le_trans ?_ (MomentSingle.setup_mono n L p le_rfl (width_le n p hk) le_rfl)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 (slots_le n p hk))) _

end DyadicRank.MomentEmit
