import HasseArithmeticClock

/-! A repeated active type with small inactive counts can require
successor systems only at the parent. Compare arithmetic expressions
directly, even at points for which retention has not been proved. -/
namespace HasseCounting.Stack.SampleSweep.Clock
open CoMoMRecursiveEvaluator CoMoMActualStep
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {M r : ℕ}

/-- The scalar call keeps the target and every slot call subtracts
a nonnegative vector. Only the closing charge can change. -/
theorem positive_add (w : ℕ) (f g : UnitTimer M r) (m : Fin M → ℕ)
    (p : Alphabet r → ℤ) (base extra : ℕ) (small : ∀ i, p i ≤ 1)
    (same : ∀ (u : Fin M → ℕ) (v : Alphabet r → ℤ), (∀ i, v i ≤ 1) → f u v = g u v) :
    pricedPositive w f m p (base + extra) = pricedPositive w g m p base + extra := by
  have shift (j : ℕ) : ∀ i, shiftedP M p j i ≤ 1 := by
    intro i
    change p i - (roundOffset M r j i : ℤ) ≤ 1
    have := small i
    omega
  have cells : (fun j (k : Fin M) =>
        childTicks w (f (VertexCoverMoments.bump m k) (shiftedP M p j))) =
      fun j (k : Fin M) =>
        childTicks w (g (VertexCoverMoments.bump m k) (shiftedP M p j)) := by
    funext j k
    rw [same _ _ (shift j)]
  rw [pricedPositive, pricedPositive, cells, same m p small]
  simp only [Nat.add_assoc]

theorem arithmetic_zero (h w t : ℕ) (m : Fin M → ℕ) (p : Alphabet r → ℤ) :
    arithmeticFinish w h t 0 m p = unitFinish h w r m := by
  rw [arithmeticFinish, levelTicks, unitFinish, prepareLevelTicks, countLevelTicks, Nat.zero_mul]
  omega

theorem arithmetic_small (h w t M r : ℕ) (m : Fin M → ℕ)
    (p : Alphabet r → ℤ) (small : ∀ i, p i ≤ 1) :
    pricedVisit (arithmeticPrice h w t) M w r m p =
      pricedVisit (unitPrice h w) M w r m p := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    have low : ∀ i, subTarget p i ≤ 1 := fun i => small (.inl i)
    have close : arithmeticPrice h w t M r m p = unitPrice h w M r m p := by
      have level : (p (active (Alphabet r))).toNat - 1 = 0 := by
        have := small (active (Alphabet r))
        omega
      rw [arithmeticPrice, level, arithmetic_zero] <;> rfl
    have same := positive_add w (pricedVisit (arithmeticPrice h w t) M w r)
      (pricedVisit (unitPrice h w) M w r) m (subTarget p) (unitPrice h w M r m p) 0 low ih
    simp only [Nat.add_zero] at same
    funext root
    simp only [pricedVisit, close, same, ih m _ low]

/-- All strictly positive active targets take the same descent branch. -/
theorem visit_positive (price : FramePrice) (w : ℕ) (m : Fin M → ℕ)
    (p : Alphabet (r+1) → ℤ) (pos : 0 < p (active (Alphabet r))) :
    pricedVisit price M w (r+1) m p true =
      coordinate true w 1 + (2 + pricedPositive w (pricedVisit price M w r) m
        (subTarget p) (price M r m p) + 1) := by
  have same : coordinate true w (p (active (Alphabet r))) = coordinate true w 1 := by
    simp [coordinate, nextTicks, activeTicks, not_lt.mpr pos.le]
  simp only [pricedVisit, same, ite_eq_right (not_lt.mpr pos.le), ite_eq_right pos.ne',
    ite_eq_left (rfl : true = true)]

end HasseCounting.Stack.SampleSweep.Clock
