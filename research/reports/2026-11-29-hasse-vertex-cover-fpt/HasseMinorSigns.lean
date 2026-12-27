import HasseSignClock
import HasseGridFormula

/-! Certify the signs of the actual grid visits. The appended row stays
last, since sorting it into the other rows can reverse the sign. -/
namespace HasseCounting.Stack.Minor
open Grid Odometer Differences
set_option maxHeartbeats 1500000

def detCurve (m : ℕ) (A : ℕ → ℕ → ℕ → ℤ) (t : ℕ) :=
  (Matrix.of fun i j : Fin m => A t i j).det

/-- The row through order m uses just the samples first, …, first + m. -/
def SignRow (first m : ℕ) (A : ℕ → ℕ → ℕ → ℤ) : Prop :=
  let f := detCurve m A
  0 < f first * f first ∧ ∀ j ≤ m, 0 ≤ f first * difference j f first

theorem SignRow.propagate {first m : ℕ} {A : ℕ → ℕ → ℕ → ℤ} (row : SignRow first m A)
    (step : ∀ i j a, A (a+1) i j - A a i j = A 1 i j - A 0 i j)
    {t : ℕ} (ht : first ≤ t) : 0 < detCurve m A first * detCurve m A t ∧
      SignRow t m A := by
  have eq : detCurve m A = fun b => Det.psum m (A b) (m^m) :=
    funext fun b => (Det.psum_det m (A b)).symm
  have stop (a : ℕ) : difference (m+1) (detCurve m A) a = 0 := by
    rw [eq]
    exact Det.psum_difference A step m a
  obtain ⟨pos, allRows⟩ := rows_from stop row.1 row.2 t ht
  refine ⟨pos, ?_, fun j hj => ?_⟩
  · rcases mul_pos_iff.mp pos with ⟨_,b⟩ | ⟨_,b⟩
    · exact mul_pos_iff.mpr (Or.inl ⟨b,b⟩)
    · exact mul_pos_iff.mpr (Or.inr ⟨b,b⟩)
  · have bound := allRows j hj
    rcases mul_pos_iff.mp pos with ⟨a,b⟩ | ⟨a,b⟩
    · exact mul_nonneg b.le (le_of_not_gt fun h => (not_lt.mpr bound) (mul_neg_of_pos_of_neg a h))
    · exact mul_nonneg_of_nonpos_of_nonpos b.le
        (le_of_not_gt fun h => (not_lt.mpr bound) (mul_neg_of_neg_of_pos a h))

theorem SignRow.tail {first m : ℕ} {A : ℕ → ℕ → ℕ → ℤ} (row : SignRow first m A)
    (step : ∀ i j a, A (a+1) i j - A a i j = A 1 i j - A 0 i j)
    {t : ℕ} (ht : first ≤ t) : 0 < detCurve m A first * detCurve m A t :=
  (row.propagate step ht).1

def RoundSigns (D B : ℕ → ℕ → ℤ) (c M first : ℕ) (w : List ℕ) : Prop :=
  let ps := picks w 0 c
  let qs := picks w c M
  ps.length = qs.length →
    (ps ≠ [] → SignRow first ps.length (fun b => sub (pt D B b) qs ps)) ∧
    ∀ k ∈ skips w c M, SignRow first (ps.length+1) (fun b => augSub (pt D B b) qs ps k)

def SweepSigns (D B : ℕ → ℕ → ℤ) (c M first : ℕ) : Prop :=
  ∀ j < 2^(c+M), RoundSigns D B c M first (unrank 2 (c+M) (2^(c+M)-1-j))

private theorem entry_step (D B : ℕ → ℕ → ℤ) (i j a : ℕ) :
    pt D B (a+1) i j - pt D B a i j = pt D B 1 i j - pt D B 0 i j := by
  simp only [pt, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  ring

theorem roundValues_transfer {D B : ℕ → ℕ → ℤ} {c M first t : ℕ} {w : List ℕ}
    (rows : RoundSigns D B c M first w) (ht : first ≤ t)
    (f g : ℤ → ℕ) (same : ∀ x y : ℤ, 0 < x*y → f y = g x) :
    (roundValues (pt D B t) c M w).map f =
      (roundValues (pt D B first) c M w).map g := by
  by_cases hl : (picks w 0 c).length = (picks w c M).length
  · obtain ⟨raw, aug⟩ := rows hl
    simp only [roundValues, ite_eq_left hl, List.map_append, List.map_map]
    refine congrArg₂ List.append ?_ ?_
    · by_cases nil : picks w 0 c = []
      · simp only [ite_eq_left nil, List.map_nil]
      · simp only [ite_eq_right nil, List.map_singleton]
        refine congrArg (fun x => [x]) (same _ _ ?_)
        refine (raw nil).tail ?_ ht
        intro i j a
        unfold sub
        exact entry_step D B _ _ a
    · refine List.map_congr_left fun k hk => ?_
      apply same
      refine (aug k hk).tail ?_ ht
      intro i j a
      by_cases hj : j = (picks w 0 c).length
      · simp [augSub, hj]
      · simp only [augSub, ite_eq_right hj]
        exact entry_step D B _ _ a
  · simp [roundValues, hl]

theorem visitsSum_transfer {D B : ℕ → ℕ → ℤ} {c M first t : ℕ}
    (rows : SweepSigns D B c M first) (ht : first ≤ t)
    (f g : ℤ → ℕ) (same : ∀ x y : ℤ, 0 < x*y → f y = g x) :
    visitsSum (pt D B t) c M f = visitsSum (pt D B first) c M g := by
  unfold visitsSum
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [roundValues_transfer (rows j (Finset.mem_range.mp hj)) ht f g same]

theorem visitsSum_tail {D B : ℕ → ℕ → ℤ} {c M first t : ℕ}
    (rows : SweepSigns D B c M first) (ht : first ≤ t)
    (f : ℤ → ℕ) (same : ∀ x y : ℤ, 0 < x*y → f y = f x) :
    visitsSum (pt D B t) c M f = visitsSum (pt D B first) c M f := by
  exact visitsSum_transfer rows ht f f same

end HasseCounting.Stack.Minor
