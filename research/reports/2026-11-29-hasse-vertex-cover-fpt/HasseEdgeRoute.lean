import HasseEdgeChildren

/-! Strip the eight unused columns of the two-label core. Replacing
the count in the third column by one leaves the inactive targets,
scalar call, slot calls and the width unchanged. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open CoMoMRecursiveEvaluator CoMoMActualStep HasseCounting.Stack.SampleSweep.Clock
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

private def threeTargets (m : ℕ) : Alphabet 3 → ℤ :=
  let xs : List ℕ := [1,1,m+1,0,0,0,0,0,0,0,0]
  let p := fun i : Alphabet 11 => (xs.map (fun x => (x : ℤ))).getD (Exec.number 11 i).val 0
  subTarget (subTarget (subTarget (subTarget
    (subTarget (subTarget (subTarget (subTarget p)))))))

private theorem inactive (m : ℕ) :
    subTarget (threeTargets m) = fun _ : Alphabet 2 => (1 : ℤ) := by
  funext i
  rcases i with (i|⟨⟩)|⟨⟩
  · exact Empty.elim i
  · rfl
  · rfl

private def zeroPrefix (w x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => coordinate true w 0 + zeroPrefix w x k

private def routeCharge (W : ℕ) :=
  16*W+14 + (1 + 8 * coordinate true (W-1) 0 + coordinate true (W-1) 1 + 2 + 1 + 2)

private theorem edge_route (price : FramePrice) (n m : ℕ) :
    let W := Reader.pairWidth 2 n
    let w := W-1
    pricedRoot price 2 n [1,1,m+1,0,0,0,0,0,0,0,0] =
      routeCharge W + pricedPositive w (pricedVisit price 6 w 2) (fun _ => 1)
        (fun _ => 1) (price 6 2 (fun _ => 1) (threeTargets m)) := by
  intro W w
  have pos : 0 < threeTargets m (active (Alphabet 2)) := by
    change 0 < ((m+1 : ℕ) : ℤ)
    omega
  change 16*W+14 + (1 + zeroPrefix w
    (pricedVisit price 6 w 3 (fun _ => 1) (threeTargets m) true) 8 + 2) = _
  rw [visit_positive _ _ _ _ pos, inactive, routeCharge]
  simp only [zeroPrefix, w]
  omega

set_option maxRecDepth 750

-- Exchange the two closing charges with symbolic subcalls. Reducing the
-- six-slot price at the actual pair width would unfold the child bank.
private theorem exchange_finish (w c A B x y : ℕ) (f g : UnitTimer 6 2)
    (u : Fin 6 → ℕ) (p : Alphabet 2 → ℤ)
    (first : A = c + pricedPositive w f u p x)
    (second : B = c + pricedPositive w g u p y)
    (same : ∀ (v : Fin 6 → ℕ) (q : Alphabet 2 → ℤ), (∀ i, q i ≤ 1) → f v q = g v q)
    (small : ∀ i, p i ≤ 1) :
    A + y = B + x := by
  have replace := positive_add w f g u p x 0 small same
  simp only [Nat.add_zero] at replace
  rw [first, second, replace]
  simp only [pricedPositive, Nat.add_assoc]
  rw [Nat.add_comm x y]

private theorem edge_close (w t m : ℕ) (u : Fin 6 → ℕ) :
    arithmeticPrice 2 w t 6 2 u (threeTargets m) =
      arithmeticFinish w 2 t m u (fun _ : Alphabet 2 => 1) := by
  have activeCount : (threeTargets m (active (Alphabet 2))).toNat - 1 = m := by
    change ((m+1 : ℕ) : ℤ).toNat - 1 = m
    rw [Int.toNat_natCast, Nat.add_sub_cancel]
  rw [arithmeticPrice, activeCount, inactive]

/-- Isolate the only finish with more than one copy of its active
type. The comparison keeps the original width even in the unit term. -/
theorem edge_arithmetic_root (m n t : ℕ) :
    let w := Reader.pairWidth 2 n - 1
    arithmeticRoot 2 n t [1,1,m+1,0,0,0,0,0,0,0,0] +
      unitFinish 2 w 2 (fun _ : Fin 6 => 1) =
    unitRoot 2 n [1,1,1,0,0,0,0,0,0,0,0] +
      arithmeticFinish w 2 t m (fun _ : Fin 6 => 1) (fun _ : Alphabet 2 => 1) := by
  intro w
  let a := arithmeticPrice 2 w t
  let b := unitPrice 2 w
  let u : Fin 6 → ℕ := fun _ => 1
  let p : Alphabet 2 → ℤ := fun _ => 1
  have first := edge_route (arithmeticPrice 2 w t) n m
  dsimp only at first
  rw [edge_close w t m u] at first
  exact exchange_finish w (routeCharge (Reader.pairWidth 2 n))
    (pricedRoot a 2 n [1,1,m+1,0,0,0,0,0,0,0,0])
    (pricedRoot b 2 n [1,1,0+1,0,0,0,0,0,0,0,0])
    (arithmeticFinish w 2 t m u p) (b 6 2 u (threeTargets 0))
    (pricedVisit a 6 w 2) (pricedVisit b 6 w 2) u p
    first (edge_route b n 0) (arithmetic_small 2 w t 6 2) (fun _ => le_rfl)

end HasseCounting.Stack.SampleSweep.Segment
