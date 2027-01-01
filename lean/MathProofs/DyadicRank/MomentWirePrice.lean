import MathProofs.DyadicRank.MomentWireGate

/-! A digit bound on each tape and on all added movements.
The actual reservation uses the capped register count. -/
noncomputable section
namespace DyadicRank.MomentWire
open Batch (bits)
open MomentWidth (trials residue)
open MomentTail (prime_digits trial_bound)
open MomentSingle (slots width registerDigits)
open Tape.Ram (frameBits)
variable {n K L g : ℕ}

def workLimit (n h g u p : ℕ) :=
  let B := residue h u (bits p)
  let D := h+1+bits g
  let A := registerDigits h D p
  let z := (n+1)*g
  2*slots n z p*B + (z+1)*frameBits B A + (D+1)

def portLimit (n h u p : ℕ) :=
  let T := trials h u p
  max (residue h u (bits p)*T) ((2+p)*n*(T+1))

theorem space_le (M p : ℕ) (hk : K ≤ L) (hl : L ≤ (n+1)*g) :
    space n K L M p ≤ workLimit n (bits n) g (bits M) p := by
  have hd := MomentShore.count_digits hl
  have ha := (MomentEmit.width_le n p hk).trans (MomentSingle.width_digits n L p hd)
  have hc := (MomentWidth.succ_digits L).trans (Nat.succ_le_succ hd)
  have hb := prime_digits n M p
  have hs := MomentEmit.slots_le n p (hk.trans hl)
  dsimp only [space,MomentEmit.footprint,workLimit,frameBits]
  gcongr

theorem port_le (n M p : ℕ) : port n M p ≤ portLimit n (bits n) (bits M) p :=
  max_le_max (Nat.mul_le_mul (prime_digits n M p) (trial_bound n M p))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (MomentWidth.output_bound n M p)))

def passes (n K L M p : ℕ) :=
  (3*space n K L M p+3*port n M p+2) + (overhead n K L M p + ioMoves n M p)

def allowance (n h g u p : ℕ) :=
  let F := workLimit n h g u p
  let J := portLimit n h u p
  (3*F+3*J+2) + (trials h u p*(9*F) + 9*J)

theorem passes_le (M p : ℕ) (hk : K ≤ L) (hl : L ≤ (n+1)*g) :
    passes n K L M p ≤ allowance n (bits n) g (bits M) p := by
  have hf := space_le M p hk hl
  have hj := port_le n M p
  have hu : ioMoves n M p ≤ 9*portLimit n (bits n) (bits M) p := by
    unfold port at hj
    unfold ioMoves
    omega
  have hw : moves n K L p (Sieve.Pinned.primeWidth (WordSieve.bound n M p)) ≤
      9*workLimit n (bits n) g (bits M) p := by
    unfold space MomentEmit.footprint at hf
    unfold moves area MomentEmit.footprint
    omega
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 3 hf) (Nat.mul_le_mul_left 3 hj)) _)
    (Nat.add_le_add (Nat.mul_le_mul (trial_bound n M p) hw) hu)

def price (n e h g u p : ℕ) :=
  MomentKey.price n e h g u p + allowance n h g u p

end DyadicRank.MomentWire
