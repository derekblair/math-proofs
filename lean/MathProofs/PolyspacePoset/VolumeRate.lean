import MathProofs.PolyspacePoset.Rate

/-! The arithmetic part of the faster rate. All five coefficients are
compared over the rationals, before taking the 20000th root. -/

namespace PolyspacePoset.Volume

def target : ℚ := 30893/12500
def correction : ℚ := 29/30 * (825/841) * (49/48)

set_option exponentiation.threshold 21000 in
set_option maxHeartbeats 2000000 in
theorem five_products :
    (2:ℚ)^1030 * (5/2)^18970 < target^20000 ∧
    (8/3:ℚ)^620 * (24/25)^18970 * (3/2)^410 < 1 ∧
    (31/35:ℚ)^620 * (35/36)^18970 * (64/9)^211 * (8/3)^199 < 1 ∧
    correction^18970 * (16/3)^211 * (8/3)^199 < 1 ∧
    (48/49:ℚ)^18970 * (8/3)^398 < 1 := by
  norm_num [target,correction]

def priceU (n m x : ℕ) : ℚ := 2^n * (8/3)^m * (31/35)^x
def priceA (n m x y s : ℕ) : ℚ :=
  (5/2)^n * (24/25)^m * (35/36)^x * correction^y * (48/49)^s
def priceB (n m x y : ℕ) : ℚ := 2^n * (3/2)^m * (64/9)^x * (16/3)^y
def priceC (n m x y s : ℕ) : ℚ := 2^n * (3/2)^m * (8/3)^(x+y+2*s)

theorem product_identity (n m x y s : ℕ) :
    priceU n m x ^ 620 * priceA n m x y s ^ 18970 *
      priceB n m x y ^ 211 * priceC n m x y s ^ 199 =
    ((2:ℚ)^1030 * (5/2)^18970)^n *
      ((8/3)^620 * (24/25)^18970 * (3/2)^410)^m *
      ((31/35)^620 * (35/36)^18970 * (64/9)^211 * (8/3)^199)^x *
      (correction^18970 * (16/3)^211 * (8/3)^199)^y *
      ((48/49)^18970 * (8/3)^398)^s := by
  have algebra (a b c d e f g h i j k : ℚ) :
      (a^n*b^m*c^x)^620 * (d^n*e^m*f^x*g^y*h^s)^18970 *
        (a^n*i^m*j^x*k^y)^211 * (a^n*i^m*b^(x+y+2*s))^199 =
      (a^1030*d^18970)^n * (b^620*e^18970*i^410)^m *
      (c^620*f^18970*j^211*b^199)^x *
      (g^18970*k^211*b^199)^y * (h^18970*b^398)^s := by
    simp only [mul_pow,← pow_mul,pow_add]
    ring
  exact algebra 2 (8/3) (31/35) (5/2) (24/25) (35/36) correction (48/49) (3/2) (64/9) (16/3)

theorem least_price (n m x y s : ℕ) :
    min (min (priceU n m x) (priceA n m x y s))
      (min (priceB n m x y) (priceC n m x y s)) ≤ target^n := by
  let u := priceU n m x
  let a := priceA n m x y s
  let b := priceB n m x y
  let c := priceC n m x y s
  let p := min (min u a) (min b c)
  have hp : 0 ≤ p := by
    unfold p u a b c priceU priceA priceB priceC correction
    positivity
  have hu : p ≤ u := (min_le_left ..).trans (min_le_left ..)
  have ha : p ≤ a := (min_le_left ..).trans (min_le_right ..)
  have hb : p ≤ b := (min_le_right ..).trans (min_le_left ..)
  have hc : p ≤ c := (min_le_right ..).trans (min_le_right ..)
  have mono {d e : ℚ} (h : d ≤ e) (hd : 0 ≤ d) (i : ℕ) := pow_le_pow_left₀ hd h i
  obtain ⟨h1,h2,h3,h4,h5⟩ := five_products
  have hc' : 0 < correction := by unfold correction; norm_num
  apply (pow_le_pow_iff_left₀ hp (by unfold target; positivity) (by decide : 20000 ≠ 0)).mp
  calc
    p^20000 = p^620 * p^18970 * p^211 * p^199 := by rw [← pow_add,← pow_add,← pow_add]
    _ ≤ u^620 * a^18970 * b^211 * c^199 := by
      have := hp.trans hu
      have := hp.trans ha
      have := hp.trans hb
      exact mul_le_mul (mul_le_mul (mul_le_mul (mono hu hp _) (mono ha hp _)
        (by positivity) (by positivity)) (mono hb hp _) (by positivity) (by positivity))
        (mono hc hp _) (by positivity) (by positivity)
    _ ≤ (target^n)^20000 := by
      rw [product_identity,← pow_mul,Nat.mul_comm n 20000,pow_mul]
      have aux {d e : ℚ} (hd : 0 ≤ d) (he : 0 ≤ e) (h : e < 1) (i : ℕ) :
          d * e^i ≤ d := mul_le_of_le_one_right hd (pow_le_one₀ he h.le)
      apply (aux (by positivity) (by positivity) h5 s).trans
      apply (aux (by positivity) (by positivity) h4 y).trans
      apply (aux (by positivity) (by positivity) h3 x).trans
      apply (aux (by positivity) (by positivity) h2 m).trans
      exact mono h1.le (by positivity) n

end PolyspacePoset.Volume
