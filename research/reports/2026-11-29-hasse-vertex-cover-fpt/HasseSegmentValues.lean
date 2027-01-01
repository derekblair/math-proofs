import HasseSegmentUnique

/-! The machine observes a fixed-width accumulator. Its true subtotals
fit, but the store check alone cannot distinguish all natural numbers
proposed by an external witness. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem subtotal_le (I : Input) {j : ℕ} (le : j ≤ Loop.rounds I) :
    Loop.subtotal I j ≤ count I := by
  rw [← Ctrl.terms_eq I]
  unfold Loop.subtotal
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le) (fun _ _ _ => Nat.zero_le _)

/-- Reading the actual incoming accumulator recovers the natural
subtotal, even in the last successful trial. -/
theorem read_subtotal (I : Input) (d : Cut) (good : Valid I d)
    (sum : d.acc = Loop.subtotal I d.index) :
    value (before I d (.work .acc)) = d.acc := by
  have fit : d.acc < 2 ^ Points.interpWidth I.n :=
    (sum.le.trans (subtotal_le I good.1.le)).trans_lt (Points.interpWidth_count I)
  exact Routines.value_enc_nat _ _ fit

def shifted (I : Input) (d : Cut) (m : ℕ) : Cut :=
  {d with acc := d.acc + 2^Points.interpWidth I.n * m}

theorem shifted_before (I : Input) (d : Cut) (m : ℕ) :
    before I (shifted I d m) = before I d := by
  have word : enc (Points.interpWidth I.n) (shifted I d m).acc =
      enc (Points.interpWidth I.n) d.acc := by
    have modEq : ((shifted I d m).acc : ℤ) % 2^Points.interpWidth I.n =
        (d.acc : ℤ) % 2^Points.interpWidth I.n := by
      apply Routines.emod_shift (m : ℤ)
      simp [shifted]
    unfold enc
    rw [modEq]
  have same : parked I (shifted I d m) = parked I d := by
    funext x
    cases x with
    | work v => cases v <;> first | rfl | exact word
    | _ => rfl
  exact congrArg (Cons.staged loop I d.index (.work .wd) (Points.interpWidth I.n)) same

/-- Arbitrarily large aliases pass the two replay checks. The canonical
test rejects every positive shift of the first natural subtotal. -/
theorem shifted_rejected {I : Input} {y : List Bool} {last : ℕ} {d : Cut} {ds : List Cut}
    (ok : canonical I ⟨y, last, d :: ds⟩ = true) (m : ℕ) (pos : 0 < m) :
    both I y last (shifted I d m :: ds) = true ∧
      canonical I ⟨y, last, shifted I d m :: ds⟩ = false := by
  constructor
  · have runs : both I y last (d :: ds) = true := ((canonical_iff I _).mp ok).2
    simp only [both, check, replay, Bool.and_eq_true, atCall_iff] at runs ⊢
    rw [shifted_before]
    exact runs
  · apply Bool.eq_false_iff.mpr
    intro accepted
    have eq := canonical_unique I ok accepted
    have same : d.acc = (shifted I d m).acc :=
      congrArg (fun w : Schedule => ((w.cuts.map Cut.acc).headD 0)) eq
    have add : 0 < 2 ^ Points.interpWidth I.n * m := Nat.mul_pos (pow_pos (by decide) _) pos
    change d.acc = d.acc + 2 ^ Points.interpWidth I.n * m at same
    omega

end HasseCounting.Stack.SampleSweep.Segment
