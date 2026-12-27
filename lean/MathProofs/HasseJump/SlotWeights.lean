import MathProofs.HasseJump.CountFolds
import MathProofs.HasseJump.SlotDenominator

/-! # Integral endpoint weights in fixed-width arithmetic

A row contributes its signed difference product once, and every other
row contributes its square. Multiplying by the endpoint factor gives
the weight times the common positive denominator.
-/
namespace HasseJump.Clique.Slots.Packed
open Binary (Word)
open CountWord Grid Finset

def baseWord (k m : ℕ) := CountWord.product k m fun _ => [false,true]

def nodeWord (k m i : ℕ) :=
  plus k [true] (total k i fun _ => baseWord k m)

def skipProduct (k d i : ℕ) (f : ℕ → Word) :=
  CountWord.product k (d+1) fun j => bif decide (j = i) then [true] else f j

def difference (k m d i : ℕ) :=
  skipProduct k d i fun j =>
    plus k (nodeWord k m i) (times k (minusOne k) (nodeWord k m j))

def squareWord (k m d i : ℕ) :=
  let w := difference k m d i
  times k w w

def divisor (k m d : ℕ) := CountWord.product k (d+1) (squareWord k m d)

def endpointWord (k m d i : ℕ) (top : Bool) :=
  bif top then [true] else skipProduct k d i fun j => times k (minusOne k) (nodeWord k m j)

def weightWord (k m d i : ℕ) (top : Bool) :=
  times k (times k (difference k m d i) (skipProduct k d i (squareWord k m d)))
    (endpointWord k m d i top)

theorem baseWord_spec (k m : ℕ) : Lift k (baseWord k m) ((2^m : ℕ) : ℚ) := by
  have two : Lift k [false,true] 2 := by
    simpa [Binary.value] using Lift.raw k [false,true]
  have h := Lift.product (k := k) (l := m) (f := fun _ => [false,true]) (g := fun _ => 2)
    (fun _ _ => two)
  rw [prod_const,card_range] at h
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact h

private theorem nodeWord_spec (k m i : ℕ) : Lift k (nodeWord k m i) (nodes m i) := by
  have h := Lift.total (k := k) (l := i) (f := fun _ => baseWord k m)
    (g := fun _ => ((2^m : ℕ) : ℚ)) (fun _ _ => baseWord_spec k m)
  rw [sum_const,card_range,nsmul_eq_mul] at h
  exact (Lift.one k).add h

private theorem skip_spec {k d i : ℕ} {f : ℕ → Word} {g : ℕ → ℚ}
    (h : ∀ j ∈ range (d+1), Lift k (f j) (g j)) :
    Lift k (skipProduct k d i f) (others d i g) := by
  have same : (range (d+1)).erase i = (range (d+1)).filter (fun j => j ≠ i) := by
    ext j
    rw [mem_erase,mem_filter,and_comm]
  rw [others,same,prod_filter,skipProduct]
  apply Lift.product
  intro j hj
  by_cases e : j = i
  · rw [decide_eq_true e,Bool.cond_true,ite_eq_right (not_not.mpr e)]
    exact Lift.one k
  · rw [decide_eq_false e,Bool.cond_false,ite_eq_left e]
    exact h j hj

private theorem difference_spec (k m d i : ℕ) :
    Lift k (difference k m d i) (delta (nodes m) d i) := by
  unfold difference delta
  apply skip_spec
  intro j _
  rw [sub_eq_add_neg]
  exact (nodeWord_spec k m i).add (nodeWord_spec k m j).neg

private theorem squareWord_spec (k m d i : ℕ) :
    Lift k (squareWord k m d i) (squareRow m d i) := by
  rw [squareRow_eq]
  exact (difference_spec k m d i).mul (difference_spec k m d i)

theorem divisor_spec (k m d : ℕ) : Lift k (divisor k m d) (denom m d) := by
  rw [denom,Nat.cast_prod,divisor]
  exact Lift.product fun i _ => squareWord_spec k m d i

private theorem endpointWord_spec (k m d i : ℕ) (top : Bool) :
    Lift k (endpointWord k m d i top) (multiplier (nodes m) d i top) := by
  cases top with
  | true => exact Lift.one k
  | false =>
    rw [endpointWord,multiplier,Bool.cond_false,Bool.cond_false]
    apply skip_spec
    exact fun j _ => (nodeWord_spec k m j).neg

theorem weightWord_spec (k m d i : ℕ) (hi : i ∈ range (d+1)) (top : Bool) :
    Lift k (weightWord k m d i top) ((denom m d : ℚ) * weights (nodes m) d (endpoint d top) i) := by
  let rest := others d i fun j => (squareRow m d j : ℚ)
  have hrest : Lift k (skipProduct k d i (squareWord k m d)) rest :=
    skip_spec fun j _ => squareWord_spec k m d j
  have eq : (denom m d : ℚ) = delta (nodes m) d i * delta (nodes m) d i * rest := by
    unfold rest others
    rw [denom,Nat.cast_prod,← mul_prod_erase _ _ hi,squareRow_eq m d i]
  have cancel : (denom m d : ℚ) * weights (nodes m) d (endpoint d top) i =
      delta (nodes m) d i * rest * multiplier (nodes m) d i top := by
    rw [eq,← endpoint_delta (nodes_injective m) d i hi top]
    ring
  rw [cancel]
  exact ((difference_spec k m d i).mul hrest).mul (endpointWord_spec k m d i top)

end HasseJump.Clique.Slots.Packed
