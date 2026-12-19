import MathProofs.DyadicRank.Moments
import MathProofs.DyadicRank.Tiles

/-! Price the products on the padded shapes of Tiles. Scalar charges
include forming the features, weighting, pairing and accumulating.
The tile price includes the accumulation of each tile into its output. -/
noncomputable section
namespace DyadicRank.Hier
variable {V K : Type}

/-- A square tile costs d^w plus a budget of d^w for its d² additions.
Reconstruction uses a product per kernel, pairing uses two products. -/
def rectCost (R S : ℕ) (w : ℝ) (a : Rect V K) : ℝ :=
  let p := a.length
  let k := p/2
  let x := Fintype.card (Index (a.take k))
  let y := Fintype.card (Index (a.drop k))
  if S ≤ 1 then 0 else
  if S < R^k then
    (p:ℝ)*2*tileCharge S R p w + (p+3:ℝ)*S*S
  else
    4*tileCharge S R p w + ((p+1:ℝ)*S*(x+y:ℝ) + 2*x*y)

def overhead (p : ℕ) : ℝ := 10*p+20

private theorem direct (S R : ℝ) (p : ℕ) (w : ℝ)
    (hs : 1 ≤ S) (hr : 1 ≤ R) (hw : 2 ≤ w) (hc : S < R^(p/2)) :
    S*S ≤ charge S R p w := by
  unfold charge
  dsimp only
  split
  next h =>
    calc
      _ ≤ S*R := by gcongr
      _ ≤ S*R*S^(w-2) := le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hs (by linarith))
  next =>
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr (by linarith))

private theorem grouped (S R : ℝ) (p : ℕ) (w : ℝ) (hp : 2 ≤ p)
    (hs : 1 ≤ S) (hr : 1 ≤ R) (hw : 2 ≤ w) (hc : R^(p/2) ≤ S) :
    S*R^(p-p/2) ≤ charge S R p w := by
  have he : R ≤ R^(p/2) := by simpa using pow_le_pow_right₀ hr (show 1 ≤ p/2 by omega)
  unfold charge
  dsimp only
  rw [ite_eq_right (not_lt.mpr (he.trans hc)), ite_eq_right (not_lt.mpr hc)]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (hr.trans he) (by linarith))

theorem rectCost_le (R S : ℕ) (w : ℝ) (a : Rect V K)
    (hp : 2 ≤ a.length) (hr : 1 ≤ R) (hw : 2 ≤ w) (ha : ∀ p ∈ a, p.length ≤ R) :
    rectCost R S w a ≤ overhead a.length * charge S R a.length w := by
  have hR : 1 ≤ (R : ℝ) := by exact_mod_cast hr
  have hb : 0 ≤ charge S R a.length w := by
    unfold charge
    dsimp only
    split_ifs <;> positivity
  unfold rectCost
  dsimp only
  split
  · unfold overhead; positivity
  next h =>
    have hs : 1 ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
    have ht := tileCharge_le S R a.length w (by linarith) hR
    split
    next h' =>
      have hd := direct S R a.length w hs hR hw (by exact_mod_cast h')
      have hf := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ a.length+3 by positivity)
      have hh := mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ a.length*2 by positivity)
      unfold overhead
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a.length) hb]
    next h' =>
      have hc : (R:ℝ)^(a.length/2) ≤ S := by exact_mod_cast (le_of_not_gt h')
      have hg := grouped S R a.length w hp hs hR hw hc
      obtain ⟨hx,hy⟩ := dimensions R a ha (a.length/2) (by omega)
      let x := Fintype.card (Index (a.take (a.length/2)))
      let y := Fintype.card (Index (a.drop (a.length/2)))
      have hx' : (x:ℝ) ≤ (R:ℝ)^(a.length/2) := by exact_mod_cast hx
      have hy' : (y:ℝ) ≤ (R:ℝ)^(a.length-a.length/2) := by exact_mod_cast hy
      have hx'' := hx'.trans (pow_le_pow_right₀ hR (show a.length/2 ≤ a.length-a.length/2 by omega))
      have h₁ := (mul_le_mul_of_nonneg_left hx'' (Nat.cast_nonneg (α := ℝ) S)).trans hg
      have h₂ := (mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α := ℝ) S)).trans hg
      have h₃ := (mul_le_mul (hx'.trans hc) hy' (by positivity) (by positivity)).trans hg
      have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
        (show (0:ℝ) ≤ a.length+1 by positivity)
      unfold overhead
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a.length) hb]

end DyadicRank.Hier
