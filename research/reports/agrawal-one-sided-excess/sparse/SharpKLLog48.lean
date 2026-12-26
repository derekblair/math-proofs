import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpKL
open Real
open scoped BigOperators
def logScale48 : Nat := 2^48
def logNum48 (b i : Nat) : Nat := 2*logScale48*b^(2*i+1)
def logDen48 (d i : Nat) : Nat := (2*i+1)*d^(2*i+1)
def logFloor48 (b d : Nat) : Nat :=
  ∑ i ∈ Finset.range 16, logNum48 b i / logDen48 d i

private theorem logTermFloor_sound {b d i : Nat} (hd : 0 < d) :
    ((logNum48 b i / logDen48 d i : Nat):ℝ) ≤
      2*(logScale48:ℝ)*(((b:ℝ)/(d:ℝ))^(2*i+1)/(2*(i:ℝ)+1)) ∧
    2*(logScale48:ℝ)*(((b:ℝ)/(d:ℝ))^(2*i+1)/(2*(i:ℝ)+1)) ≤
      ((logNum48 b i / logDen48 d i + 1 : Nat):ℝ) := by
  have hdd : 0 < logDen48 d i := by unfold logDen48; positivity
  have hDen : (0:ℝ) < (logDen48 d i:ℝ) := by exact_mod_cast hdd
  have hl := Nat.div_mul_le_self (logNum48 b i) (logDen48 d i)
  have hu : logNum48 b i < (logNum48 b i / logDen48 d i + 1)*logDen48 d i :=
    (Nat.div_lt_iff_lt_mul hdd).mp (Nat.lt_succ_self _)
  have he : 2*(logScale48:ℝ)*(((b:ℝ)/(d:ℝ))^(2*i+1)/(2*(i:ℝ)+1)) =
      (logNum48 b i:ℝ)/(logDen48 d i:ℝ) := by
    have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
    unfold logNum48 logDen48
    push_cast
    rw [div_pow]
    field_simp [hdp.ne']
  rw [he]
  exact ⟨(le_div_iff₀ hDen).2 (by exact_mod_cast hl),
    (div_le_iff₀ hDen).2 (by exact_mod_cast hu.le)⟩

theorem logFloor48_sound (b d : Nat) (hd : 0 < d) (hb : 3*b ≤ d) :
    (logFloor48 b d:ℝ) ≤
      (logScale48:ℝ)*log ((1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ))) ∧
    (logScale48:ℝ)*log ((1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ))) ≤
      (logFloor48 b d + 17 : Nat) := by
  let r : ℝ := (b:ℝ)/(d:ℝ)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hb' : 3*(b:ℝ) ≤ (d:ℝ) := by exact_mod_cast hb
  have hr : r ≤ 1/3 := (div_le_iff₀ hd').2 (by linarith)
  have hr₁ : r < 1 := by linarith
  have hs : 0 < (logScale48:ℝ) := by norm_num [logScale48]
  let P : ℝ := ∑ i ∈ Finset.range 16, r^(2*i+1)/(2*(i:ℝ)+1)
  have hL : (logFloor48 b d:ℝ) ≤ 2*(logScale48:ℝ)*P := by
    unfold logFloor48
    push_cast
    dsimp [P]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (logTermFloor_sound (b:=b) (i:=i) hd).1
  have hU : 2*(logScale48:ℝ)*P ≤ (logFloor48 b d:ℝ)+16 := by
    dsimp [P]
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range 16, ((logNum48 b i / logDen48 d i + 1 : Nat):ℝ) :=
        Finset.sum_le_sum fun i _ => (logTermFloor_sound (b:=b) (i:=i) hd).2
      _ = _ := by
        unfold logFloor48
        push_cast
        rw [Finset.sum_add_distrib]
        simp
  have hl : P ≤ 1/2*log ((1+r)/(1-r)) := Real.sum_range_le_log_div hr₀ hr₁ 16
  have hu : 1/2*log ((1+r)/(1-r)) ≤ P+r^(2*16+1)/(1-r^2) :=
    Real.log_div_le_sum_range_add hr₀ hr₁ 16
  have hpw : r^(33:Nat) ≤ (1/3:ℝ)^33 := pow_le_pow_left₀ hr₀ hr 33
  have hsq : r^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hr₀ hr 2
  have hrem : 2*(logScale48:ℝ)*(r^(33:Nat)/(1-r^2)) ≤ 1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by nlinarith : 0<1-r^2)).2
    calc
      _ ≤ 2*(logScale48:ℝ)*(1/3:ℝ)^33 := mul_le_mul_of_nonneg_left hpw (by positivity)
      _ ≤ (8/9:ℝ) := by norm_num [logScale48]
      _ ≤ _ := by nlinarith
  have hle := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(logScale48:ℝ) by positivity)
  have hge := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*(logScale48:ℝ) by positivity)
  push_cast
  change _ ≤ (logScale48:ℝ)*log ((1+r)/(1-r)) ∧
    (logScale48:ℝ)*log ((1+r)/(1-r)) ≤ _
  change 2*(logScale48:ℝ)*(1/2*log ((1+r)/(1-r))) ≤
    2*(logScale48:ℝ)*(P+r^(33:Nat)/(1-r^2)) at hge
  exact ⟨by linarith only [hL,hle],by linarith only [hU,hge,hrem]⟩

theorem logRatio48_sound (P Q : Nat) (hQ : 0 < Q) (hl : Q ≤ P) (hu : P ≤ 2*Q) :
    (logFloor48 (P-Q) (P+Q):ℝ) ≤ (logScale48:ℝ)*log ((P:ℝ)/(Q:ℝ)) ∧
    (logScale48:ℝ)*log ((P:ℝ)/(Q:ℝ)) ≤ (logFloor48 (P-Q) (P+Q)+17:Nat) := by
  have hd : 0 < P+Q := by omega
  have hb : 3*(P-Q) ≤ P+Q := by omega
  have h := logFloor48_sound (P-Q) (P+Q) hd hb
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hD' : (0:ℝ) < (P:ℝ)+Q := by positivity
  have he : (1+((P-Q:Nat):ℝ)/((P+Q:Nat):ℝ))/(1-((P-Q:Nat):ℝ)/((P+Q:Nat):ℝ)) =
      (P:ℝ)/(Q:ℝ) := by
    push_cast [Nat.cast_sub hl]
    have hne : 1 - ((P:ℝ)-Q)/((P:ℝ)+Q) ≠ 0 := by
      rw [← div_self hD'.ne', ← sub_div]
      apply div_ne_zero _ hD'.ne'
      linarith
    field_simp [hQ'.ne',hD'.ne',hne]
    ring
  rwa [he] at h

#print axioms logFloor48_sound
#print axioms logRatio48_sound

def reduceDen (P : Nat) : Nat → Nat → Nat × Nat
  | 0, Q => (Q,0)
  | fuel+1, Q =>
      if P ≤ 2*Q then (Q,0)
      else let r := reduceDen P fuel (2*Q); (r.1,r.2+1)

theorem reduceDen_spec {P Q fuel : Nat} (hQP : Q ≤ P)
    (hbig : P ≤ 2^(fuel+1)*Q) :
    let r := reduceDen P fuel Q
    r.1 = Q*2^r.2 ∧ r.1 ≤ P ∧ P ≤ 2*r.1 := by
  induction fuel generalizing Q with
  | zero =>
    simp [reduceDen]
    exact ⟨hQP, by simpa using hbig⟩
  | succ f ih =>
    by_cases hs : P ≤ 2*Q
    · simp [reduceDen,hs,hQP]
    · have hq2 : 2*Q ≤ P := by omega
      have hb2 : P ≤ 2^(f+1)*(2*Q) := by
        simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hbig
      have h := ih hq2 hb2
      simp only [reduceDen,hs,ite_false]
      refine ⟨?_,h.2.1,h.2.2⟩
      rw [h.1,pow_succ]
      ac_rfl

def logLift48 (P Q e : Nat) : Nat × Nat :=
  let L := logFloor48 (P-Q) (P+Q)
  let C := logFloor48 1 3
  (L+e*C,L+e*C+17*(e+1))

theorem logLift48_sound {P Q e : Nat} (hQ : 0 < Q) (hQP : Q ≤ P) (hPQ : P ≤ 2*Q) :
    ((logLift48 P Q e).1:ℝ) ≤
       (logScale48:ℝ)*log (((P:ℝ)/(Q:ℝ))*(2:ℝ)^e) ∧
    (logScale48:ℝ)*log (((P:ℝ)/(Q:ℝ))*(2:ℝ)^e) ≤
       ((logLift48 P Q e).2:ℝ) := by
  have hp : 0 < P := lt_of_lt_of_le hQ hQP
  have hP' : (0:ℝ) < P := by exact_mod_cast hp
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hlog := Real.log_mul (div_ne_zero hP'.ne' hQ'.ne')
    (pow_ne_zero e (by norm_num : (2:ℝ)≠0))
  rw [hlog, Real.log_pow]
  have h := logRatio48_sound P Q hQ hQP hPQ
  push_cast at h
  have hC := logRatio48_sound 2 1 (by decide) (by decide) (by decide)
  norm_num at hC
  have hEl := mul_le_mul_of_nonneg_left hC.1 (Nat.cast_nonneg e : (0:ℝ)≤e)
  have hEu := mul_le_mul_of_nonneg_left hC.2 (Nat.cast_nonneg e : (0:ℝ)≤e)
  unfold logLift48
  push_cast
  constructor
  · nlinarith only [h.1,hEl]
  · nlinarith only [h.2,hEu]

def logDirected48 (P Q fuel : Nat) : Nat × Nat :=
  let r := reduceDen P fuel Q
  logLift48 P r.1 r.2

theorem logDirected48_sound {P Q fuel : Nat} (hQ : 0 < Q) (hQP : Q ≤ P)
    (hbig : P ≤ 2^(fuel+1)*Q) :
    ((logDirected48 P Q fuel).1:ℝ) ≤ (logScale48:ℝ)*log ((P:ℝ)/(Q:ℝ)) ∧
    (logScale48:ℝ)*log ((P:ℝ)/(Q:ℝ)) ≤ ((logDirected48 P Q fuel).2:ℝ) := by
  let r := reduceDen P fuel Q
  have h := reduceDen_spec hQP hbig
  change r.1 = Q*2^r.2 ∧ r.1 ≤ P ∧ P ≤ 2*r.1 at h
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have h2 : (0:ℝ) < (2:ℝ)^r.2 := by positivity
  have hr : 0 < r.1 := by rw [h.1]; positivity
  have he : ((P:ℝ)/(r.1:ℝ))*(2:ℝ)^r.2 = (P:ℝ)/(Q:ℝ) := by
    rw [h.1]
    push_cast
    field_simp [hQ'.ne',h2.ne']
  unfold logDirected48
  change _ ≤ (logScale48:ℝ)*log ((P:ℝ)/(Q:ℝ)) ∧
    (logScale48:ℝ)*log ((P:ℝ)/(Q:ℝ)) ≤ _
  rw [← he]
  exact logLift48_sound hr h.2.1 h.2.2

#print axioms reduceDen_spec
#print axioms logLift48_sound
#print axioms logDirected48_sound

end SharpKL
