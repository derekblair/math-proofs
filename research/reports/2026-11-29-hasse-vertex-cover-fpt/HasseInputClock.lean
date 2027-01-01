import HasseInterpolationReplay

/-! Audit the two size variables separately. The replay observer sees
the whole word, while the grid and width flows see the unary header.
The width and retained count give a floor in encoded input bits. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveGeneric
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem retained_min (I : Input) : I.n + 1 ≤ (Reader.retained I).length := by
  let c := Points.order I 0
  have good := recursiveBad_nonzero (fun i : Slot c => i.val) (fun _ _ e => Fin.ext e)
    (types c.length) (Points.roundD I 0) (Exec.exponent (types c.length))
    (fun _ _ e => (Exec.number _).injective (Fin.ext e))
  have enough := recursiveGoodSamples_enough _ (Points.roundD I 0) (Points.roundB I 0)
    (Fintype.card (Vertex I)) good
  rw [← Exec.grid_eq, Reader.retained_grid] at enough
  have le := enough.trans Finset.card_image_le
  rwa [vertex_card, Finset.card_range] at le

/-- The allowance includes two quadratic word multiplications for
each pair of indices, even for a skipped diagonal pass. -/
theorem lag_charge (a W w : ℕ) :
    4 * a^2 * W^2 ≤ Lagrange.lagrangeCost a W w := by
  simp only [Lagrange.lagrangeCost, Lagrange.lagOuterLoopCost, Lagrange.lagOuterCost,
    Lagrange.lagInnerLoopCost, Lagrange.lagInnerCost, Lagrange.mulWeightCost,
    Lagrange.pairMulCost_eq]
  ring_nf
  omega

/-- Per invocation of the original interpolation flow. -/
def callFloor (I : Input) :=
  256 * (Reader.scale (Exec.core I).length)^6 * (encodeInput I).length^4

theorem lag_floor (I : Input) :
    callFloor I ≤ 4 * (Reader.retained I).length^2 * (width I)^2 := by
  unfold callFloor
  have size : (encodeInput I).length ≤ (I.n+1)^2 := by
    rw [input_length]
    nlinarith
  calc
    _ ≤ 256 * (Reader.scale (Exec.core I).length)^6 * ((I.n+1)^2)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)
    _ = 4 * (I.n+1)^2 * (width I)^2 := by unfold width Reader.pairWidth; ring
    _ ≤ 4 * (Reader.retained I).length^2 * (width I)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (retained_min I) _))

/-- In particular, the eighth power in label count cannot simply be
lowered in the existing estimate of the full interpolation budget. -/
theorem lag_budget_range (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    let b := Lagrange.lagrangeCost (Reader.retained I).length (width I) (Points.interpWidth I.n)
    256 * (Reader.scale (Exec.core I).length)^6 * (encodeInput I).length^4 ≤ b ∧
      b ≤ lagFactor k * 2 * ((encodeInput I).length+1)^4 := by
  constructor
  · exact (lag_floor I).trans (lag_charge _ _ _)
  · rw [Nat.mul_assoc (lagFactor k) 2]
    exact (lag_bound I hk).trans (Nat.mul_le_mul_left _ (labels_eight_input I))

/-- These ratios are sharp at one and three labels respectively.
Keep the denominators until after the fourth power. -/
theorem length_ratios (I : Input) :
    3 * (I.n+1)^2 ≤ 4 * (encodeInput I).length ∧
    7 * (I.n+1)^2 ≤ 8 * ((encodeInput I).length+1) := by
  rw [input_length]
  constructor <;> zify
  · nlinarith [sq_nonneg ((I.n : ℤ) - 1)]
  · nlinarith [sq_nonneg ((I.n : ℤ) - 3)]

theorem clock_scale {t n c a b L : ℕ} (ht : t ≤ c * (n+1)^8)
    (ratio : a * (n+1)^2 ≤ b * L) :
    a^4 * t ≤ c * b^4 * L^4 := by
  calc
    _ ≤ a^4 * (c * (n+1)^8) := Nat.mul_le_mul_left _ ht
    _ = c * (a * (n+1)^2)^4 := by ring
    _ ≤ c * (b * L)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ratio _)
    _ = _ := by ring

/-- The same halt time works for every cover bound. The output check
uses only the input bits. Its computation is outside the clock. -/
def ReplayBound {L : Type} (p : Program Bus (Label L)) (C : ℕ → ℕ) (I : Input) : Prop :=
  let input := encodeInput I
  ∃ t, (∀ fuel y, Replay.accepts (Replay.run p fuel (some .header)
          (Replay.initial Private input)) y = true ↔
        t ≤ fuel ∧ y = ConvolutionReplay.bits input) ∧
    ∀ k, hasCoverAtMost I k →
      t ≤ C k * ((Exec.header input).1+1)^8 ∧
      81 * t ≤ C k * 256 * input.length^4 ∧
      2401 * t ≤ C k * 4096 * (input.length+1)^4

theorem replayBound_of_trace {L : Type} {p : Program Bus (Label L)} {C : ℕ → ℕ}
    {I : Input} {t : ℕ}
    (tr : Trace p (some .header) (slots (encodeInput I) [] [] []) none
      (slots [] [] [] (encodeCount (count I))) t)
    (bound : ∀ k, hasCoverAtMost I k → t ≤ C k * (I.n+1)^8) :
    ReplayBound p C I := by
  have labels : (Exec.header (encodeInput I)).1 = I.n := by
    rw [encodeInput, List.append_assoc, List.singleton_append, Exec.header_eq]
  unfold ReplayBound
  dsimp only
  refine ⟨t, ?_, ?_⟩
  · intro fuel y
    rw [ConvolutionReplay.bits_eq]
    exact Replay.cutoff tr fuel y
  · intro k hk
    rw [labels]
    exact ⟨bound k hk, clock_scale (bound k hk) (length_ratios I).1,
      clock_scale (bound k hk) (length_ratios I).2⟩

theorem pairedReplayBound (I : Input) : ReplayBound pairedCode pairedFactor I := by
  obtain ⟨_, tr, bound⟩ := pairedTrace_bounds I
  exact replayBound_of_trace tr fun k hk => (bound k hk).1

theorem adaptiveReplayBound (I : Input) : ReplayBound adaptiveCode adaptiveFactor I := by
  obtain ⟨_, tr, bound⟩ := adaptiveTrace I
  exact replayBound_of_trace tr fun _ hk => bound.trans (adaptiveBudget_labels I hk)

end HasseCounting.Stack.SampleSweep
