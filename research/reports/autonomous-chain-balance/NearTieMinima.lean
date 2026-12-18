import Std

namespace NearTieMinima

-- Positive rescaling of rational moments is harmless because every bound
-- below is homogeneous in first and second moments.
theorem low_lower (F M A : Nat) (hF : 0 < F) (h : 30*M ≤ 29*F)
    (moment : 2*F*F*M + M*(F-M)^2 ≤ 4*F*A) :
    1801*F*M ≤ 3600*A := by
  have hdelta : F ≤ 30*(F-M) := by omega
  have sq := Nat.pow_le_pow_left hdelta 2
  rw [Nat.mul_pow] at sq
  have sq' : F^2 ≤ 900*(F-M)^2 := by simpa using sq
  have mm := Nat.mul_le_mul_left M sq'
  have H : F*(1801*F*M) ≤ F*(3600*A) := by
    calc
      F*(1801*F*M) = 900*(2*F*F*M)+M*F^2 := by
        simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
        rw [show F*(1801*F*M)=1801*(F*F*M) by ac_rfl]
        rw [show 900*(2*F*F*M)=1800*(F*F*M) by ac_rfl]
        rw [show M*(F*F)=F*F*M by ac_rfl]
        omega
      _ ≤ 900*(2*F*F*M)+M*(900*(F-M)^2) := Nat.add_le_add_left mm _
      _ = 900*(2*F*F*M + M*(F-M)^2) := by rw [Nat.mul_add]; congr 1; ac_rfl
      _ ≤ 900*(4*F*A) := Nat.mul_le_mul_left _ moment
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left H hF

theorem near_tie_low (F G M A B : Nat)
    (hF : 0 < F) (hM : 0 < M)
    (ratio : 1999*G ≤ 2000*F)
    (lower : 1801*F*M ≤ 3600*A) (upper : B ≤ G*M) :
    B < 2*A := by
  have hB : 1999*B ≤ 2000*F*M := calc
    _ ≤ 1999*(G*M) := Nat.mul_le_mul_left _ upper
    _ = (1999*G)*M := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right M ratio
  have H : (3600*1999)*B < (3600*1999)*(2*A) := calc
    _ = 3600*(1999*B) := by ac_rfl
    _ ≤ 3600*(2000*F*M) := Nat.mul_le_mul_left _ hB
    _ = 7200000*(F*M) := by ac_rfl
    _ < 7200398*(F*M) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos hF hM)
    _ = 3998*(1801*F*M) := by ac_rfl
    _ ≤ 3998*(3600*A) := Nat.mul_le_mul_left _ lower
    _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left H

theorem normalized_high (F G M S T : Nat)
    (hF : 0 < F) (ratio : 1999*G ≤ 2000*F)
    (hMG : M ≤ G) (close : 29*F ≤ 30*M)
    (second : M^2 ≤ 2*S)
    (third : T^2 ≤ 6*G^3*(G-M)) :
    T < S := by
  have hg : 1000*G ≤ 1001*F := by omega
  have hd : 3000*(G-M) ≤ 103*F := by omega
  have hm := Nat.pow_le_pow_left close 2
  rw [Nat.mul_pow,Nat.mul_pow] at hm
  have hS : 841*F^2 ≤ 1800*S := calc
    _ ≤ 900*M^2 := by simpa using hm
    _ ≤ 900*(2*S) := Nat.mul_le_mul_left _ second
    _ = _ := by ac_rfl
  have hc := Nat.pow_le_pow_left hg 3
  have upper := Nat.mul_le_mul hc hd
  rw [Nat.mul_pow,Nat.mul_pow] at upper
  have upper' : (3000*1000^3)*T^2 ≤ ((6*103)*1001^3)*F^4 := calc
    _ ≤ (3000*1000^3)*(6*G^3*(G-M)) := Nat.mul_le_mul_left _ third
    _ = 6*((1000^3*G^3)*(3000*(G-M))) := by ac_rfl
    _ ≤ 6*((1001^3*F^3)*(103*F)) := Nat.mul_le_mul_left _ upper
    _ = _ := by rw [show F^4=F^3*F by rfl]; ac_rfl
  apply Nat.lt_of_not_ge
  intro hST
  have hTS : 841*F^2 ≤ 1800*T := Nat.le_trans hS (Nat.mul_le_mul_left _ hST)
  have hs := Nat.pow_le_pow_left hTS 2
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul] at hs
  have lower' : 841^2*F^4 ≤ 1800^2*T^2 := by simpa using hs
  have contra : ((3000*1000^3)*841^2)*F^4 ≤ (1800^2*((6*103)*1001^3))*F^4 := calc
    _ = (3000*1000^3)*(841^2*F^4) := by ac_rfl
    _ ≤ (3000*1000^3)*(1800^2*T^2) := Nat.mul_le_mul_left _ lower'
    _ = 1800^2*((3000*1000^3)*T^2) := by ac_rfl
    _ ≤ 1800^2*(((6*103)*1001^3)*F^4) := Nat.mul_le_mul_left _ upper'
    _ = _ := by ac_rfl
  have bad := Nat.le_of_mul_le_mul_right contra (Nat.pow_pos hF)
  exact (by decide : ¬ ((3000*1000^3)*841^2 ≤ 1800^2*((6*103)*1001^3))) bad

theorem near_tie_high (F G M A B S T : Nat)
    (hF : 0 < F) (ratio : 1999*G ≤ 2000*F) (hMG : M ≤ G)
    (close : 29*F ≤ 30*M) (second : M^2 ≤ 2*S)
    (third : T^2 ≤ 6*G^3*(G-M)) (base : S ≤ A) (other : B = S+T) :
    B < 2*A := by
  have h := normalized_high F G M S T hF ratio hMG close second third
  omega

theorem near_tie (F G M A B S T : Nat)
    (hF : 0 < F) (hM : 0 < M) (ratio : 1999*G ≤ 2000*F)
    (hMG : M ≤ G) (moment : 2*F*F*M + M*(F-M)^2 ≤ 4*F*A)
    (upper : B ≤ G*M) (second : M^2 ≤ 2*S)
    (third : T^2 ≤ 6*G^3*(G-M)) (base : S ≤ A) (other : B = S+T) :
    B < 2*A := by
  by_cases low : 30*M ≤ 29*F
  · exact near_tie_low F G M A B hF hM ratio (low_lower F M A hF low moment) upper
  · exact near_tie_high F G M A B S T hF ratio hMG (by omega) second third base other

end NearTieMinima
#print axioms NearTieMinima.low_lower
#print axioms NearTieMinima.near_tie_low
#print axioms NearTieMinima.normalized_high
#print axioms NearTieMinima.near_tie_high
#print axioms NearTieMinima.near_tie
