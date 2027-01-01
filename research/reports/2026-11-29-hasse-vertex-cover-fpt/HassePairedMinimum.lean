import HasseAntichainPolynomial
import HasseReplayBarrier

/-! A sharp lower bound for an observation starting at the header.
It applies to all inputs, including full cores and the one-bit input. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000

def pairedMinimum : ℕ := 54806021878359603266699481585837885

/-- The antichain polynomial has positive coefficients. On any
nonempty core even one interpolation already exceeds its constant term. -/
theorem paired_minimum (I : Input) :
    pairedMinimum ≤ pairedTicks I ∧ (pairedTicks I = pairedMinimum ↔ I.n = 0) := by
  by_cases empty : (Exec.core I).length = 0
  · rw [(zero_clocks I empty).1]
    by_cases zero : I.n = 0
    · rw [zero]
      decide
    have poly := antichain_polynomial I.n
    have base := antichain_polynomial 0
    rw [show antichainPaired 0 = pairedMinimum from by decide,
      show antichainSurcharge 0 = 0 from by decide, Nat.mul_zero, Nat.add_zero] at base
    -- The polynomial grows by n times a positive polynomial.
    have fact : antichainPolynomial I.n = antichainPolynomial 0 + I.n *
        (670546087445781233058885064338431826 +
         (1721640702325005507007773473762179799*I.n +
         2386650827964879865812793070283771536*I.n^2 +
         1904913602581326684198060440921460965*I.n^3 +
         855121566950548407896862660688240468*I.n^4 +
         190111441310669282814969376868705424*I.n^5 +
         14176404153918812569264281484481792*I.n^6 +
         217096541407638783602822074800640*I.n^7)) := by
      unfold antichainPolynomial
      ring
    rw [fact, ← base] at poly
    have slope : 670546087445781233058885064338431826 ≤ I.n *
        (670546087445781233058885064338431826 +
         (1721640702325005507007773473762179799*I.n +
         2386650827964879865812793070283771536*I.n^2 +
         1904913602581326684198060440921460965*I.n^3 +
         855121566950548407896862660688240468*I.n^4 +
         190111441310669282814969376868705424*I.n^5 +
         14176404153918812569264281484481792*I.n^6 +
         217096541407638783602822074800640*I.n^7)) :=
      (Nat.le_mul_of_pos_left (n := I.n) _ (by omega)).trans
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    omega
  have size : (Exec.core I).length ≤ I.n := by
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
    exact (Finset.card_le_univ _).trans_eq (vertex_card I)
  have len : 0 < (encodeInput I).length := by rw [input_length]; omega
  have floor : 2^872 ≤ callFloor I :=
    callFloor_bits I 1 0 (by omega) (Nat.one_le_pow 4 _ len)
  obtain ⟨_, lo, tr⟩ := paired_floor I
  rw [tr.halt_length (paired_exact I)] at lo
  have one := Nat.le_mul_of_pos_left (callFloor I) (Loop.visits_pos I)
  have large : pairedMinimum < pairedTicks I :=
    (show pairedMinimum ≤ 2^872 by decide).trans_lt ((floor.trans one).trans_lt lo)
  exact ⟨large.le, iff_of_false large.ne' (by omega)⟩

/-- At the threshold itself the empty input witnesses failure of
universal liveness. No choice of a smaller test poset can lower it. -/
theorem all_paired_live (fuel : ℕ) :
    (∀ I, stillRunning pairedCode I fuel = true) ↔ fuel < pairedMinimum := by
  constructor
  · intro live
    let I := Points.antichain 0
    have lt := (stillRunning_iff (paired_exact I) fuel).mp (live I)
    rwa [(paired_minimum I).2.mpr rfl] at lt
  · intro lt I
    exact (stillRunning_iff (paired_exact I) fuel).mpr (lt.trans_le (paired_minimum I).1)

end HasseCounting.Stack.SampleSweep.Segment
