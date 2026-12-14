import MathProofs.C4Input.Adaptive
import MathProofs.C4Input.Packed

/-! Two-sided detection implies a gap, and hence a lower bound on the
expected number of probes on the single cycle-free input. -/

noncomputable section
namespace C4Input

open Configuration MeasureTheory Finset
open scoped Classical

variable {P Q R Ω : Type} [Membership P P] [ProjectivePlane P P] [Fintype P]
  [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → Strategy Q R) (access : Input P → Q → R)

/-- Ordinary two-sided error on simple inputs in this presentation.
The only running-time assumption is integrability after capping at m. -/
structure Detects : Prop where
  law : IsProbabilityMeasure μ
  measured : ∀ g, Simple g → Integrable (fun ω => score (A ω) (access g)) μ
  time : Integrable (fun ω => (cost (edges P) (A ω) (access base) : ℝ)) μ
  sound : ∀ g, Simple g → ¬ Cycle g → probability μ A (access g) ≤ 1/3
  complete : ∀ g, Simple g → Cycle g → 2/3 ≤ probability μ A (access g)

theorem Detects.separates (h : Detects μ A access) :
    Separates μ A (edges P) (access base) (fun s => access (crossed s)) where
  baseline := h.measured base baseSimple
  alternatives := fun s => h.measured _ (crossedSimple s)
  time := h.time
  gap := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_le_sum
    intro s _
    have hn := h.sound _ baseSimple noCycle
    have hy := h.complete _ (crossedSimple s) (yesCycle s)
    linarith

/-- The factor k bounds the number of fields per probe. -/
theorem probeBound {k : ℕ} (hk : 0 < k)
    (hd : ∀ i, #{s : Switch P | access (crossed s) i ≠ access base i} ≤ k * (2 * q P ^ 3))
    (h : Separates μ A (edges P) (access base) (fun s => access (crossed s))) :
    (edges P : ℝ) ≤ 6 * k * expected μ A (edges P) (access base) := by
  have hq : (0 : ℝ) < (q P : ℝ) ^ 3 := by
    have hq' := large P
    positivity
  have hs : Fintype.card (Switch P) ≤ edges P * (k * (2 * q P ^ 3)) := by
    rw [countSwitches]
    apply Nat.mul_le_mul_left
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hk)
  have hb := coupling μ A hd hs h
  rw [countSwitches] at hb
  push_cast at hb
  apply le_of_mul_le_mul_right _ hq
  linarith only [hb]

theorem explicitBound (A : Ω → Strategy (Slot P) P) (h : Detects μ A read) :
    (edges P : ℝ) ≤ 6 * expected μ A (edges P) (read base) := by
  simpa using probeBound μ A read (k := 1) (by decide)
    (fun i => by rw [slotCount, one_mul]) (h.separates μ A read)

theorem packedBound (L : Layout P) {w : ℕ} (hw : width P ≤ w)
    (A : Ω → Strategy ℕ (Fin w → Bool)) (h : Detects μ A (window L w)) :
    (edges P : ℝ) ≤ 6 * span w (width P) * expected μ A (edges P) (window L w base) ∧
    (edges P : ℝ) * width P ≤ 18 * w * expected μ A (edges P) (window L w base) := by
  have hb := probeBound μ A (window L w) (k := span w (width P)) (Nat.succ_pos _)
    (fun i => by
      convert window_bound L w i using 1
      congr 2) (h.separates μ A _)
  refine ⟨hb, ?_⟩
  have hs : (span w (width P) : ℝ) * width P ≤ 3 * w := by exact_mod_cast span_scale hw
  have hn : 0 ≤ expected μ A (edges P) (window L w base) :=
    integral_nonneg fun _ => Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (width P)),
    mul_le_mul_of_nonneg_right hs hn]

end C4Input
