import HasseProbeResume

/-! Closed counts for all 148 restart boundaries. In a sample the
three later lengths form an arithmetic progression. A pair of samples
starts at k = 2u. Relative to the even sample the odd lengths change
by 211 - 9u. The last even sample has no partner. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def price (n : ℕ) :=
  let u := n/6
  let v := n/3%2
  let t := n%3
  let a := 407724930142686
  let d := width/4-1
  let base := a+427*u-9*u*u
  let pairs := u*(6*a+12*d+633) + (2553-36*u)*(u*(u-1)/2)
  pairs + v*(3*base+6*d) + t*(base+211*v-9*u*v) + d*(t*(t+1)/2)

private def increment (j : ℕ) :=
  let p := number j
  decide (price (j+1) = price j + (Probes.hi p-Probes.lo p))

private theorem table : (List.range 147).all increment = true := by decide +kernel

theorem price_step (j : ℕ) (h : j < 147) :
    price (j+1) = price j + (Probes.hi (number j)-Probes.lo (number j)) := by
  have ok := List.all_eq_true.mp table j (List.mem_range.mpr h)
  dsimp only [increment] at ok
  exact of_decide_eq_true ok

theorem price_prefix (n : ℕ) (h : n ≤ 147) :
    Issued.volume (ranges (later n)) = price n := by
  have prefixes : (List.range 148).all (fun k =>
      decide (Issued.volume (ranges (later k)) = price k)) = true := by
    decide +kernel
  have checked := List.all_eq_true.mp prefixes n (List.mem_range.mpr (Nat.lt_succ_of_le h))
  exact of_decide_eq_true checked

theorem price_segment {m n : ℕ} (le : m ≤ n) (last : n ≤ 147) :
    Issued.volume (ranges (segment m n)) = price n-price m := by
  have eq := (segment_spec le last).2.2.2.2
  rw [price_prefix n last,price_prefix m (le.trans last)] at eq
  omega

/-- Schedule arithmetic only. Each difference starts with the same
six completed jobs, so the three partial sums must not be added. -/
theorem third_prices :
    price 7-price 6 = 990145178717477 ∧
    price 8-price 6 = 2562710606009327 ∧
    price 9-price 6 = 4717696281875550 ∧
    price 147-price 6 = 221731725248587827 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
