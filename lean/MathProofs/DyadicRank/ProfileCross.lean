import MathProofs.DyadicRank.CountCursor
import MathProofs.DyadicRank.WordInverse
import MathProofs.DyadicRank.Wide

/-! Equality of two signed products. Use twice the input magnitude
width throughout. Test the magnitude before interpreting the sign,
so the two possible signs of a zero product agree. Only full-adder
columns are counted here. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena

def signedMul (l : ℕ) (x y : ℤ) : ℤ × ℕ :=
  let t := Wide.multiply (l+l) x.natAbs l y.natAbs
  let z := Bits.zeroTest (l+l) t.1
  let v : ℤ := t.1
  (if z.1 then 0 else if (x < 0 ↔ y < 0) then v else -v,t.2+z.2)

private theorem magnitude_lt {l : ℕ} {x y : ℤ}
    (hx : x.natAbs < 2^l) (hy : y.natAbs < 2^l) :
    x.natAbs*y.natAbs < 2^(l+l) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hx hy

private theorem signed_value (x y : ℤ) :
    (if (x < 0 ↔ y < 0) then ((x.natAbs*y.natAbs : ℕ) : ℤ)
      else -((x.natAbs*y.natAbs : ℕ) : ℤ)) = x*y := by
  rw [Nat.cast_mul,← Int.abs_eq_natAbs,← Int.abs_eq_natAbs]
  by_cases a : x < 0 <;> by_cases b : y < 0
  · simp [a,b,abs_of_neg a,abs_of_neg b]
  · simp [a,b,abs_of_neg a,abs_of_nonneg (le_of_not_gt b)]
  · simp [a,b,abs_of_nonneg (le_of_not_gt a),abs_of_neg b]
  · simp [a,b,abs_of_nonneg (le_of_not_gt a),abs_of_nonneg (le_of_not_gt b)]

theorem signedMul_spec {l : ℕ} {x y : ℤ} (hx : x.natAbs < 2^l) (hy : y.natAbs < 2^l) :
    signedMul l x y = (x*y,2*(l+l)*l+(l+l)) := by
  have h := magnitude_lt hx hy
  have hx' := hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right l l))
  simp only [signedMul,Wide.multiply_spec _ _ _ _ hx' hy h,Bits.zeroTest_spec _ h,
    decide_eq_true_eq,signed_value]
  split
  · rename_i hz
    have he : (x*y).natAbs = 0 := (Int.natAbs_mul x y).trans hz
    rw [Int.natAbs_eq_zero.mp he]
  · rfl

def crossColumns (l : ℕ) := 2*(2*(l+l)*l+(l+l))+2*(l+l)

def crossTest (l : ℕ) (x y u v : ℤ) :=
  let a := signedMul l x y
  let b := signedMul l u v
  let r := narrow (l+l) a.1.natAbs
  let s := narrow (l+l) b.1.natAbs
  let f := before r s
  let g := before s r
  (decide (¬ f.1 = true ∧ ¬ g.1 = true ∧ (a.1 < 0 ↔ b.1 < 0)),a.2+b.2+f.2+g.2)

theorem crossTest_spec {l : ℕ} {x y u v : ℤ}
    (hx : x.natAbs < 2^l) (hy : y.natAbs < 2^l)
    (hu : u.natAbs < 2^l) (hv : v.natAbs < 2^l) :
    crossTest l x y u v = (decide (x*y = u*v),crossColumns l) := by
  have ha : (x*y).natAbs < 2^(l+l) := (Int.natAbs_mul x y).trans_lt (magnitude_lt hx hy)
  have hb : (u*v).natAbs < 2^(l+l) := (Int.natAbs_mul u v).trans_lt (magnitude_lt hu hv)
  simp only [crossTest,signedMul_spec hx hy,signedMul_spec hu hv,before_spec,
    narrow_ok _ _ ha,narrow_ok _ _ hb]
  refine Prod.ext (decide_eq_decide.mpr ?_) ?_
  · simp only [decide_eq_true_eq]
    omega
  · unfold crossColumns
    ring

end DyadicRank.Cache.Slots.Deferred.Direct
