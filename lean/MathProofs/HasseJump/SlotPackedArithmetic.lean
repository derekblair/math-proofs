import MathProofs.HasseJump.SlotPackedValue
import MathProofs.HasseJump.SlotWeights
import MathProofs.HasseJump.CountQuotient
import MathProofs.HasseJump.CountPacking

/-! # Evaluating and dividing the packed numerator

The input histograms may have coefficients larger than the packing base.
Only the final digits have to fit. All sums and products are evaluated
modulo a power of two large enough for the scaled result and its divisor.
-/
namespace HasseJump.Clique.Slots.Packed
open Binary (Word)
open CountWord Grid Finset

def atBase (k m : ℕ) (ws : List Word) :=
  total k ws.length fun j =>
    times k (ws.getD j []) (CountWord.product k j fun _ => baseWord k m)

def combine (k m d : ℕ) (top : Bool) (f : ℕ → Word) :=
  total k (d+1) fun i => times k (weightWord k m d i top) (f i)

def numerator (k m u v : ℕ) (xs : Packets.Data) :=
  combine k m u true fun a => combine k m v false fun b =>
    atBase k m ((xs.getD a []).getD b [])

def denominator (k m u v : ℕ) := times k (divisor k m u) (divisor k m v)

def allowance (m u v : ℕ) :=
  2*((u+1)*(u+1)+(v+1)*(v+1))*(m+(u+v)+1)

def extractWord (l m u v : ℕ) (xs : Packets.Data) :=
  let k := l + allowance m u v + 1
  quotient l (denominator k m u v) (numerator k m u v xs)

theorem atBase_spec (k m : ℕ) (ws : List Word) :
    Lift k (atBase k m ws) (Packets.polynomial ws ((2^m : ℕ) : ℚ)) := by
  unfold atBase Packets.polynomial
  apply Lift.total
  intro j _
  have p := Lift.product (l := j) (f := fun _ => baseWord k m)
    (g := fun _ => ((2^m : ℕ) : ℚ)) (fun _ _ => baseWord_spec k m)
  rw [prod_const,card_range] at p
  exact (Lift.raw k (ws.getD j [])).mul p

private theorem combine_spec {k m d : ℕ} {c : ℚ} {f : ℕ → Word} {g : ℕ → ℚ}
    (top : Bool) (h : ∀ i, Lift k (f i) (c * g i)) :
    Lift k (combine k m d top f)
      ((denom m d : ℚ) * c * applyGrid (nodes m) d (endpoint d top) g) := by
  rw [combine,applyGrid,mul_sum]
  apply Lift.total
  intro i hi
  rw [mul_mul_mul_comm (denom m d : ℚ) c]
  exact (weightWord_spec k m d i hi top).mul (h i)

theorem numerator_spec (k m u v : ℕ) (xs : Packets.Data) :
    Lift k (numerator k m u v xs)
      (((denom m u * denom m v : ℕ) : ℚ) * project (nodes m) u v (evaluateGrid m xs)) := by
  rw [Nat.cast_mul,numerator,project]
  refine combine_spec (d := u) (m := m) (c := (denom m v : ℚ))
    (g := fun a => applyGrid (nodes m) v (pick 0) (evaluateGrid m xs a)) true ?_
  intro a
  have inner := combine_spec (k := k) (m := m) (d := v) (c := 1)
    (g := evaluateGrid m xs a) (f := fun b => atBase k m ((xs.getD a []).getD b []))
    false (fun b => by rw [one_mul]; exact atBase_spec k m _)
  rw [mul_one] at inner
  exact inner

theorem denominator_le (m u v : ℕ) : denom m u * denom m v ≤ 2^(allowance m u v) := by
  refine (Nat.mul_le_mul (denom_le m u (u+v) (Nat.le_add_right _ _))
    (denom_le m v (u+v) (Nat.le_add_left _ _))).trans_eq ?_
  rw [← pow_add]
  apply congrArg (fun e : ℕ => (2 : ℕ)^e)
  unfold allowance
  ring

/-- Exactness needs a bound on the packed answer alone. -/
theorem extractWord_eq {l m u v q : ℕ} {xs : Packets.Data}
    (eq : project (nodes m) u v (evaluateGrid m xs) = (q : ℚ)) (small : q < 2^l) :
    Binary.value (extractWord l m u v xs) = q := by
  let k := l + allowance m u v + 1
  let D := denom m u * denom m v
  have pos : 0 < D := Nat.mul_pos (denom_pos m u) (denom_pos m v)
  have bound : D * 2^l < 2^k := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (denominator_le m u v)) ?_
    rw [← pow_add,Nat.add_comm (allowance m u v) l]
    unfold k
    rw [pow_succ]
    have : 0 < 2^(l + allowance m u v) := Nat.pow_pos (by decide)
    omega
  have hd : Lift k (denominator k m u v) (D : ℚ) := by
    unfold D
    rw [Nat.cast_mul]
    exact (divisor_spec k m u).mul (divisor_spec k m v)
  have den : Binary.value (denominator k m u v) = D :=
    hd.exact_value (digit_bound k (divisor k m u) (divisor k m v).reverse)
      (lt_of_le_of_lt (Nat.le_mul_of_pos_right D (Nat.pow_pos (by decide))) bound)
  have hn : Lift k (numerator k m u v xs) ((D * q : ℕ) : ℚ) := by
    rw [Nat.cast_mul,← eq]
    exact numerator_spec k m u v xs
  have short : (numerator k m u v xs).length ≤ k := by
    unfold numerator combine
    exact total_length _ _ _
  have num : Binary.value (numerator k m u v xs) = D * q :=
    hn.exact_value short (lt_of_le_of_lt (Nat.mul_le_mul_left D small.le) bound)
  unfold extractWord
  exact quotient_eq (den.symm ▸ pos : 0 < Binary.value (denominator k m u v))
    (num.trans (congrArg (· * q) den.symm)) small

end HasseJump.Clique.Slots.Packed
