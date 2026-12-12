import SharpKLOutwardIntegralCap
import SharpKLScore48

namespace SharpKL
open Real Set

def outwardShapeDen (P D : ℕ) : ℕ := if P=0 then D else P*D

/-- Bounds at a rational scalar node from the existing integer score
verifier. The artificial sample size QD is used only to clear
denominators; no binomial coefficients of that size are constructed. -/
def outwardShapeNum48 (P Q K D : ℕ) : Int × Int :=
  if P=0 then
    let R := countLog48 D K
    (((D-K:ℕ):Int)*(logScale48:Int)-(K:Int)*(R.2:Int),
      ((D-K:ℕ):Int)*(logScale48:Int)-(K:Int)*(R.1:Int))
  else scoreBounds48 (Q*D) (P*K) P Q

theorem outwardShapeNum48_sound {P Q K D : ℕ}
    (hp : P<Q) (hK : K≤D) (hD : 0<D)
    (hSize : Q*D≤2^129) (hQSize : Q≤2^129) :
    ((outwardShapeNum48 P Q K D).1:ℝ) ≤ (logScale48:ℝ)*
      (outwardShapeDen P D:ℝ)*outwardShapeClosed ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ)) ∧
    (logScale48:ℝ)*(outwardShapeDen P D:ℝ)*outwardShapeClosed ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ)) ≤
      ((outwardShapeNum48 P Q K D).2:ℝ) := by
  have hQR : (0:ℝ)<Q := by exact_mod_cast (Nat.zero_lt_of_lt hp)
  have hDR : (0:ℝ)<D := by exact_mod_cast hD
  have hY : (K:ℝ)/(D:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hDR).2 (by exact_mod_cast hK)⟩
  by_cases hP : P=0
  · subst P
    simp only [outwardShapeNum48,outwardShapeDen,outwardShapeClosed,ite_eq_left rfl,
      Prod.fst,Prod.snd,Nat.cast_zero,zero_div]
    have hDs : D≤2^129 := by
      have hq : 1≤Q := Nat.zero_lt_of_lt hp
      exact (by simpa only [one_mul] using Nat.mul_le_mul_right D hq : D≤Q*D).trans hSize
    have hL := countLog48_weighted_sound hK hDs
    have hm : (D:ℝ)*((K:ℝ)/(D:ℝ))=(K:ℝ) := by field_simp [hDR.ne']
    push_cast at hL ⊢
    rw [Nat.cast_sub hK]
    have hE : (logScale48:ℝ)*(D:ℝ)*((K:ℝ)/(D:ℝ)*log ((K:ℝ)/(D:ℝ))+1-(K:ℝ)/(D:ℝ)) =
        ((D:ℝ)-(K:ℝ))*(logScale48:ℝ) -
          (logScale48:ℝ)*(-(K:ℝ)*log ((K:ℝ)/(D:ℝ))) := by
      field_simp [hDR.ne']
      ring
    rw [hE]
    exact ⟨by linarith only [hL.2],by linarith only [hL.1]⟩
  have hPP : 0<P := Nat.pos_of_ne_zero hP
  have hPR : (0:ℝ)<P := by exact_mod_cast hPP
  have hpR : 0<(P:ℝ)/(Q:ℝ) := div_pos hPR hQR
  have hpR1 : (P:ℝ)/(Q:ℝ)<1 := (div_lt_one hQR).2 (by exact_mod_cast hp)
  have hn : 0<Q*D := Nat.mul_pos (Nat.zero_lt_of_lt hp) hD
  have hKn : P*K≤Q*D := Nat.mul_le_mul hp.le hK
  have hCoord : ((P*K:ℕ):ℝ)/((Q*D:ℕ):ℝ)=((P:ℝ)/(Q:ℝ))*((K:ℝ)/(D:ℝ)) := by
    push_cast
    ring
  have hClamp : ((P:ℝ)/(Q:ℝ))*((K:ℝ)/(D:ℝ))≤(P:ℝ)/(Q:ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hY.2 hpR.le
  have hE : binScore (Q*D) (P*K) ((P:ℝ)/(Q:ℝ)) =
      ((P*D:ℕ):ℝ)*outwardShapeClosed ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ)) := by
    rw [←unitKL_obs hn hKn,hCoord]
    have h := outwardZ_shape (σ:=((Q*D:ℕ):ℝ)) hpR hpR1 hY
    unfold outwardZ unitLowerKL at h
    rw [min_eq_right hClamp] at h
    rw [h,outwardShapeClosed,ite_eq_right hpR.ne']
    have he : ((Q*D:ℕ):ℝ)*((P:ℝ)/(Q:ℝ))=((P*D:ℕ):ℝ) := by
      push_cast
      field_simp [hQR.ne']
    rw [he]
  have hS := scoreBounds48_sound hKn hSize hPP hp hQSize
  rw [hE] at hS
  simpa only [outwardShapeNum48,outwardShapeDen,ite_eq_right hP,mul_assoc] using hS

#print axioms outwardShapeNum48_sound
end SharpKL
