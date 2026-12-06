import SharpKLBinScore
import SharpKLLog48
import SharpKLBoxCover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace SharpKL
open Real SharpKL.Cover

def countLog48 (n j : Nat) : Nat × Nat :=
  if j = 0 then (0,0) else logDirected48 n j 128

theorem countLog48_weighted_sound {n j : Nat} (hjn : j ≤ n) (hsize : n ≤ 2^129) :
    ((j*(countLog48 n j).1 : Nat):ℝ) ≤
      (logScale48:ℝ)*(-(j:ℝ)*log ((j:ℝ)/(n:ℝ))) ∧
    (logScale48:ℝ)*(-(j:ℝ)*log ((j:ℝ)/(n:ℝ))) ≤
      ((j*(countLog48 n j).2 : Nat):ℝ) := by
  by_cases hj : j=0
  · simp [hj,countLog48]
  · have hjp := Nat.pos_of_ne_zero hj
    have hpos : (0:ℝ) < j := by exact_mod_cast hjp
    have hnp : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le hjp hjn
    have hb : n ≤ 2^(128+1)*j :=
      hsize.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (2^129) (show 1≤j from hjp))
    have hl := logDirected48_sound hjp hjn (fuel:=128) hb
    have hi : (n:ℝ)/(j:ℝ) = ((j:ℝ)/(n:ℝ))⁻¹ := by field_simp [hpos.ne',hnp.ne']
    rw [hi,log_inv] at hl
    have lo := mul_le_mul_of_nonneg_left hl.1 hpos.le
    have up := mul_le_mul_of_nonneg_left hl.2 hpos.le
    unfold countLog48
    simp only [hj,ite_false,Nat.cast_mul]
    constructor
    · nlinarith only [lo]
    · nlinarith only [up]

def scoreBounds48 (n k P Q : Nat) : Int × Int :=
  let l := n-k
  let A := logDirected48 Q P 128
  let B := logDirected48 Q (Q-P) 128
  let C := countLog48 n k
  let D := countLog48 n l
  ((k : Int)*A.1 + (l : Int)*B.1 - (k : Int)*C.2 - (l : Int)*D.2,
   (k : Int)*A.2 + (l : Int)*B.2 - (k : Int)*C.1 - (l : Int)*D.1)

theorem scoreBounds48_sound {n k P Q : Nat} (hk : k ≤ n) (hn : n ≤ 2^129)
    (hp : 0 < P) (hpq : P < Q) (hq : Q ≤ 2^129) :
    ((scoreBounds48 n k P Q).1:ℝ) ≤ (logScale48:ℝ)*binScore n k ((P:ℝ)/(Q:ℝ)) ∧
    (logScale48:ℝ)*binScore n k ((P:ℝ)/(Q:ℝ)) ≤ ((scoreBounds48 n k P Q).2:ℝ) := by
  have hl : n-k ≤ n := Nat.sub_le _ _
  have hp' : (0:ℝ) < P := by exact_mod_cast hp
  have hq' : (0:ℝ) < Q := by exact_mod_cast lt_trans hp hpq
  have hPQr : (P:ℝ) < Q := by exact_mod_cast hpq
  have hm : 0 < Q-P := by omega
  have hbP : Q ≤ 2^(128+1)*P :=
    hq.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (2^129) (show 1≤P from hp))
  have hbM : Q ≤ 2^(128+1)*(Q-P) :=
    hq.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (2^129) (show 1≤Q-P from hm))
  have A := logDirected48_sound hp hpq.le (fuel:=128) hbP
  have B := logDirected48_sound hm (Nat.sub_le _ _) (fuel:=128) hbM
  have C := countLog48_weighted_sound hk hn
  have D := countLog48_weighted_sound hl hn
  have hp_inv : (Q:ℝ)/(P:ℝ) = ((P:ℝ)/(Q:ℝ))⁻¹ := by
    field_simp [hp'.ne',hq'.ne']
  have hq_inv : (Q:ℝ)/((Q-P:Nat):ℝ) = (1-(P:ℝ)/(Q:ℝ))⁻¹ := by
    rw [Nat.cast_sub hpq.le]
    have hne : (1:ℝ)-(P:ℝ)/(Q:ℝ) ≠ 0 :=
      (sub_pos.mpr ((div_lt_one hq').2 hPQr)).ne'
    field_simp [hp'.ne',hq'.ne',hne,(sub_pos.mpr hPQr).ne']
  rw [hp_inv,log_inv] at A
  rw [hq_inv,log_inv] at B
  have aL := mul_le_mul_of_nonneg_left A.1 (Nat.cast_nonneg k : (0:ℝ)≤k)
  have aU := mul_le_mul_of_nonneg_left A.2 (Nat.cast_nonneg k : (0:ℝ)≤k)
  have bL := mul_le_mul_of_nonneg_left B.1 (Nat.cast_nonneg (n-k) : (0:ℝ)≤((n-k:Nat):ℝ))
  have bU := mul_le_mul_of_nonneg_left B.2 (Nat.cast_nonneg (n-k) : (0:ℝ)≤((n-k:Nat):ℝ))
  push_cast at C D
  unfold scoreBounds48 binScore scoreFun
  push_cast
  constructor
  · nlinarith only [aL,bL,C.2,D.2]
  · nlinarith only [aU,bU,C.1,D.1]

def roundScoreLo18 (L : Int) : Nat := L.toNat/(2^30)
def roundScoreHi18 (U : Int) : Nat := ceilDiv U.toNat (2^30)

theorem roundScoreLo18_sound {L : Int} {z : ℝ} (hz : 0 ≤ z)
    (h : (L:ℝ) ≤ (logScale48:ℝ)*z) :
    (roundScoreLo18 L:ℝ)/(2:ℝ)^18 ≤ z := by
  by_cases hL : 0 ≤ L
  · have hi := Nat.div_mul_le_self L.toNat (2^30)
    have hi' : (roundScoreLo18 L:ℝ)*(2:ℝ)^30 ≤ (L:ℝ) := by
      have hN : (roundScoreLo18 L:ℝ)*(2:ℝ)^30 ≤ (L.toNat:ℝ) := by
        unfold roundScoreLo18
        exact_mod_cast hi
      have hEq : (L.toNat:ℝ) = (L:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hL)
      exact hN.trans_eq hEq
    apply (div_le_iff₀ (by norm_num)).2
    norm_num [logScale48] at *
    linarith only [h,hi']
  · have h0 : L.toNat = 0 := Int.toNat_of_nonpos (le_of_not_ge hL)
    simpa [roundScoreLo18,h0] using hz

theorem roundScoreHi18_sound {U : Int} {z : ℝ} (hz : 0 ≤ z)
    (h : (logScale48:ℝ)*z ≤ (U:ℝ)) :
    z ≤ (roundScoreHi18 U:ℝ)/(2:ℝ)^18 := by
  have hu : 0 ≤ U := by
    exact_mod_cast (le_trans (mul_nonneg (Nat.cast_nonneg _) hz) h)
  have h0 := Int.toNat_of_nonneg hu
  have hi := le_ceilDiv_mul U.toNat (2^30) (by decide)
  have hi' : (U:ℝ) ≤ (roundScoreHi18 U:ℝ)*(2:ℝ)^30 := by
    rw [← h0]
    unfold roundScoreHi18
    exact_mod_cast hi
  apply (le_div_iff₀ (by norm_num)).2
  norm_num [logScale48] at *
  linarith only [h,hi']

#print axioms countLog48_weighted_sound
#print axioms scoreBounds48_sound
#print axioms roundScoreLo18_sound
#print axioms roundScoreHi18_sound
end SharpKL
