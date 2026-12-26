import MathProofs.DyadicRank.PanelTraffic
import MathProofs.DyadicRank.WordStrips

/-! A single panel determinant with its coefficient setup and index sweeps.
The recursion is a static schedule with shared products. -/
noncomputable section
namespace DyadicRank.Rank48
open Finset

/-- Reduce and invert 16 once. Charge the three signed reductions and
one scaling product for each of the 48 by 16 coefficient positions. -/
def prepare (b p : ℕ) (hp : p.Prime) : Tables × ℕ :=
  let c := Bits.reduce b p 5
  let u := Sparse.inverseWord b 5 p hp 16
  let scale := fun r a => Bits.times b p (c (post r a)).1 b u.1
  (⟨fun r a => (c (left r a)).1, fun r a => (c (right r a)).1,
    fun r a => (scale r a).1⟩,
   u.2 + ∑ r ∈ range 48, ∑ a : Ix,
     ((c (left r a)).2 + (c (right r a)).2 + (c (post r a)).2 + (scale r a).2))

def setupCost (b : ℕ) :=
  let c := 4*(b+1)*5
  c + 2*b*Bits.productCost b + 48*(16*(c+c+c+Bits.productCost b))

theorem prepare_spec (b p : ℕ) (hp : p.Prime) :
    prepare b p hp = (generate b p, setupCost b) := by
  refine Prod.ext rfl ?_
  have hix : Fintype.card Ix = 16 := by simp [Ix]
  simp only [prepare,Sparse.inverseWord_columns,Bits.reduce,Bits.times_cost,
    sum_const,card_univ,hix,card_range,smul_eq_mul,setupCost,Bits.productCost]

end DyadicRank.Rank48

namespace DyadicRank.PanelDet

/-- Reduction, setup, one determinant and the scans and sign sweeps at
the index width of the padded square. -/
def trialCost (b k d : ℕ) :=
  let m := Nat.clog 2 d
  d*d*(4*(b+1)*k) + Rank48.setupCost b + detCost b m + traffic m m

def trialRate (b k m : ℕ) :=
  4*(4*(b+1)*k) + Rank48.setupCost b +
    4*(8*b+148000)*SevenWords.price b + 32*(5*m+2)

theorem side_sq_le (m : ℕ) : (2^m)^2 ≤ 4*48^(m/2) := by
  rw [← pow_mul,mul_comm m 2,pow_mul,show (2:ℕ)^2 = 4 by decide]
  calc
    _ ≤ (4:ℕ)^(2*(m/2)+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by
      rw [pow_succ,mul_comm,pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

theorem trialCost_le (b k d : ℕ) :
    trialCost b k d ≤ trialRate b k (Nat.clog 2 d) * 48^(Nat.clog 2 d / 2) := by
  let m := Nat.clog 2 d
  have hd : d*d ≤ 4*48^(m/2) := by
    rw [← sq]
    exact (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) d) 2).trans (side_sq_le m)
  have ht := (traffic_le m m).trans (Nat.mul_le_mul_left _ ((indexCost_le m).trans
    (Nat.mul_le_mul_left 8 (side_sq_le m))))
  have hc : Rank48.setupCost b ≤ Rank48.setupCost b * 48^(m/2) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  change d*d*(4*(b+1)*k) + Rank48.setupCost b + detCost b m + traffic m m ≤
    trialRate b k m * 48^(m/2)
  unfold trialRate
  linarith only [Nat.mul_le_mul_right (4*(b+1)*k) hd,hc,cost_le b m,
    Quadrants.total_work b m,Nat.zero_le (Rank48.layer b m),ht]

theorem scale_exponent (d : ℕ) (hd : 0 < d) :
    (48:ℝ)^(Nat.clog 2 d / 2) ≤ (2*(d:ℝ))^(14/5:ℝ) := by
  let m := Nat.clog 2 d
  have hu : (4:ℝ)^(m/2) ≤ 2*d := by
    suffices (4:ℕ)^(m/2) ≤ 2*d by exact_mod_cast this
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*(m/2) ≤ m by omega)).trans
      (Fermat.two_pow_clog_lt hd).le
  calc
    _ ≤ ((4:ℝ)^(14/5:ℝ))^(m/2) :=
      pow_le_pow_left₀ (by norm_num) Rank48.exponent.1 _
    _ = ((4:ℝ)^(m/2))^(14/5:ℝ) := by
      rw [← Real.rpow_mul_natCast (by norm_num),mul_comm (14/5:ℝ),
        Real.rpow_natCast_mul (by norm_num)]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hu (by norm_num)

/-- The dimension exponent concerns one residue. The rate retains the
word widths and the index width. The natural bound also covers order zero. -/
theorem trialCost_exponent (b k d : ℕ) (hd : 0 < d) :
    (trialCost b k d : ℝ) ≤
      trialRate b k (Nat.clog 2 d) * (2*(d:ℝ))^(14/5:ℝ) := by
  calc
    _ ≤ (trialRate b k (Nat.clog 2 d) : ℝ) * (48:ℝ)^(Nat.clog 2 d / 2) := by
      exact_mod_cast trialCost_le b k d
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_exponent d hd) (Nat.cast_nonneg _)

end DyadicRank.PanelDet
