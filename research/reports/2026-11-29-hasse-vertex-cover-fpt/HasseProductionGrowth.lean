import HasseProductionTime
import HasseSweepGrowth

/-! Even without evaluating any kernel, the part of the record clock
outside the point solves has a fixed leading coefficient. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def leadingTicks (h n : ℕ) := 36 * Reader.scale h ^ 3 * (n+1)^5

def sweepFactorBound (k : ℕ) :=
  sweepError (Reader.scale (2*k)^3) (Reader.countFactor k)

def productionError (k : ℕ) :=
  Points.gridFactor k + cleanupFactor k + prepFactor k + sweepFactorBound k

theorem productionError_prim : Nat.Primrec productionError := by
  refine plus (g := sweepFactorBound)
    (plus (plus Points.gridFactor_primitive cleanup_prim) prepFactor_prim) ?_
  have cube : Nat.Primrec (fun k => Reader.scale (2*k)^3) :=
    power (Reader.scale_primitive.comp
      (HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id)) (Nat.Primrec.const 3)
  unfold sweepFactorBound sweepError
  with_reducible repeat' first
    | exact cube
    | exact Reader.countFactor_primitive
    | exact Nat.Primrec.const _
    | apply HasseCounting.plus
    | apply HasseCounting.times
    | apply HasseCounting.power

private theorem grid_padding (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    limit I + 1 ≤ I.n + 1 + Reader.countFactor k := by
  have hh : (Exec.core I).length ≤ 2*k := by
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
    exact chosen_le hk
  have he : Points.pointsExp (Exec.core I).length ≤ 2^4*(2*k+1)^2 := by
    unfold Points.pointsExp types
    nlinarith
  have atZero := Points.points_two_pow (Exec.core I).length 0
  rw [Nat.zero_add, mul_one] at atZero
  have hc : Layout.points (Exec.core I).length 0 + 1 ≤ Reader.countFactor k :=
    atZero.trans (Nat.pow_le_pow_right (by decide) he)
  unfold limit
  unfold Layout.points gridSize at hc ⊢
  omega

theorem sweepTicks_bounds (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    leadingTicks (Exec.core I).length I.n ≤ sweepTicks (Exec.core I).length I.n ∧
    sweepTicks (Exec.core I).length I.n ≤ leadingTicks (Exec.core I).length I.n +
      sweepFactorBound k * (I.n+1)^4 := by
  let h := (Exec.core I).length
  let test := Reader.gridBit (Exec.core I) (Fintype.card (Vertex I))
  have eq : Reader.kept test (limit I) = Reader.retained I := by
    unfold test limit Reader.retained
    rw [vertex_card]
  obtain ⟨lo, hi⟩ := Reader.kept_sum_bounds test (limit I)
  have len := Reader.kept_length_le test (limit I)
  rw [eq] at lo hi len
  have bound := sweepCharge_bounds I.n (Reader.scale h ^ 3) (Reader.countFactor k)
    (limit I) (Reader.retained I).length (Reader.retained I).sum
    (retained_min I) len (grid_padding I hk) lo hi
  have hh : h ≤ 2*k := by
    unfold h
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
    exact chosen_le hk
  have hs : Reader.scale h ≤ Reader.scale (2*k) := by
    unfold Reader.scale Reader.countFactor bitFactor entryFactor gridFactor
      CoMoMParameterDegree.degreeBound types
    gcongr <;> omega
  have err : sweepError (Reader.scale h ^ 3) (Reader.countFactor k) ≤ sweepFactorBound k := by
    unfold sweepFactorBound sweepError
    gcongr
  have W : Reader.pairWidth (Exec.core I).length I.n =
      8 * Reader.scale (Exec.core I).length ^ 3 * (I.n+1)^3 := by
    rw [Reader.pairWidth, mul_pow, ← mul_assoc]
  simp only [leadingTicks, sweepTicks, Reader.tableNodes_eq]
  rw [W]
  exact ⟨bound.1, bound.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ err) _)⟩

/-- The difference between production and its point solves has leading
term 36 scale(h)^3 (n+1)^5, with a uniform quartic error in label count. -/
theorem production_bounds (I : Input) (d : Cut) (valid : Valid I d)
    {k : ℕ} (hk : hasCoverAtMost I k) :
    let main := (pointTimes I d).sum + leadingTicks (Exec.core I).length I.n
    main ≤ recordDuration I d ∧
      recordDuration I d ≤ main + productionError k * (I.n+1)^4 := by
  obtain ⟨lo, hi⟩ := sweepTicks_bounds I hk
  have grid := (gridDuration_spec I d).1.trans (Points.gridOfCost_labels I hk)
  have cleanBound := cleanup_bound I hk
  have prep : prepareTicks (Exec.core I).length I.n ≤ prepTime I :=
    Nat.add_le_add (scaleTicks_le _) (finish_bound _ _ (by unfold Reader.scale; omega))
  have grow {t f : ℕ} (a : t ≤ f * (I.n+1)^3) : t ≤ f * (I.n+1)^4 :=
    raise a (Nat.succ_pos _) (by decide)
  have g := grow grid
  have c := grow cleanBound
  have p := grow (prep.trans (prep_bound I hk))
  rw [recordDuration_eq I d valid, variableTicks, productionCharge, productionError,
    Nat.add_mul, Nat.add_mul, Nat.add_mul]
  constructor <;> omega

/-- At least 2^1215 transitions are needed just to produce the records
on a nonempty proper core, even with the point solves discounted. -/
theorem production_floor (I : Input) (d : Cut) (valid : Valid I d)
    (pos : 0 < (Exec.core I).length) (lt : (Exec.core I).length < I.n) :
    (pointTimes I d).sum + 2^1215 < recordDuration I d := by
  obtain ⟨m, pairs⟩ := core_pairs I
  have two : 2 ≤ (Exec.core I).length := by omega
  have four : 4 ≤ I.n + 1 := by omega
  have scale : 2^400 ≤ Reader.scale (Exec.core I).length := by
    have e : 400 ≤ 2^4 * (2*(Exec.core I).length+1)^2 :=
      Nat.mul_le_mul_left (2^4) (Nat.pow_le_pow_left
        (show 5 ≤ 2*(Exec.core I).length+1 by omega) 2)
    have b : 2^400 ≤ Reader.countFactor (Exec.core I).length :=
      Nat.pow_le_pow_right (by decide) e
    exact b.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have floor : 2^1215 < leadingTicks (Exec.core I).length I.n := by
    calc
      _ < 36 * ((2:ℕ)^400)^3 * 4^5 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 36 (Nat.pow_le_pow_left scale 3))
        (Nat.pow_le_pow_left four 5)
  have lo := (production_bounds I d valid (hasseCover_at_most_n I)).1
  omega

/-- A standalone literal trial cannot reach the reconstruction boundary
within this budget. This concerns the prefix itself, before Lagrange. -/
theorem production_timeout (I : Input) (d : Cut) (valid : Valid I d)
    (pos : 0 < (Exec.core I).length) (lt : (Exec.core I).length < I.n)
    (fuel : ℕ) (short : fuel ≤ 2^1215) :
    Replay.flowTrial recordFlow (callCells I d) fuel = none := by
  have floor := production_floor I d valid pos lt
  rw [Replay.flowTrial_cutoff (observeRecords_spec I d valid).2.1 (callCells_eq I d),
    if_neg (show ¬ recordDuration I d ≤ fuel by omega)]

end HasseCounting.Stack.SampleSweep.Segment
