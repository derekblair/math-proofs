import Std
namespace Sharper
theorem cubic (a c : Nat) (h : c ≤ a) :
    27*c^2*(a-c) ≤ 4*a^3 := by
  have e : a = c+(a-c) := by omega
  by_cases h1 : 2*a ≤ 3*c
  · have h2 : 3*c = 2*a+(3*c-2*a) := by omega
    have eq : 4*a^3 = 27*c^2*(a-c)+(3*c-2*a)^2*(3*c+a) := by
      grind
    omega
  · have h2 : 2*a = 3*c+(2*a-3*c) := by omega
    have eq : 4*a^3 = 27*c^2*(a-c)+(2*a-3*c)^2*(3*c+a) := by
      grind
    omega
theorem monotone (F x y : Nat) (hxy : x ≤ y) (hyF : y ≤ F) :
    x*(2*F^2+(F-x)^2) ≤ y*(2*F^2+(F-y)^2) := by
  let u := y-x
  let v := F-y
  have ey : y=x+u := by omega
  have ef : F=x+u+v := by omega
  have d1 : F-x=u+v := by omega
  have d2 : F-y=v := by rfl
  have e : y*(2*F^2+(F-y)^2) =
      x*(2*F^2+(F-x)^2)+u*(2*x^2+3*x*u+2*x*v+2*u^2+4*u*v+3*v^2) := by
    rw [d1,d2,ey,ef]
    grind
  omega

theorem nearTie (F G M A B S T : Nat)
    (hF : 0 < F) (hM : 0 < M) (hMF : M ≤ F) (hMG : M ≤ G)
    (ratio : 200*G ≤ 203*F)
    (moment : 2*F^2*M+M*(F-M)^2 ≤ 4*F*A)
    (upper : B ≤ G*M) (third : 9*T^2 ≤ 8*G^3*(G-M))
    (base : S ≤ A) (other : B=S+T) : B < 2*A := by
  by_cases low : 500*M ≤ 413*F
  · have d : 87*F ≤ 500*(F-M) := by omega
    have sq := Nat.pow_le_pow_left d 2
    rw [Nat.mul_pow,Nat.mul_pow] at sq
    have m := Nat.mul_le_mul_left M sq
    have L : 507569*F^2*M ≤ 1000000*F*A := by
      have t := Nat.mul_le_mul_left 250000 moment
      grind
    have U := Nat.mul_le_mul_right M ratio
    have BB := Nat.mul_le_mul_left 200 upper
    have U2 : 200*B ≤ 203*F*M := by grind
    have U3 := Nat.mul_le_mul_left (5000*F) U2
    have p : 0 < F^2*M := Nat.mul_pos (Nat.pow_pos hF) hM
    have neq : 1015000*F^2*M < 1015138*F^2*M := by
      have t := Nat.mul_lt_mul_of_pos_right (by decide : 1015000 < 1015138) p
      grind
    have L2 := Nat.mul_le_mul_left 2 L
    have res : (1000000*F)*B < (1000000*F)*(2*A) := by grind
    exact Nat.lt_of_mul_lt_mul_left res
  · have close : 413*F ≤ 500*M := by omega
    have big := monotone (500*F) (413*F) (500*M) close (Nat.mul_le_mul_left _ hMF)
    have d1 : 500*F-413*F=87*F := by omega
    have d2 : 500*F-500*M=500*(F-M) := by omega
    rw [d1,d2] at big
    have L : 209625997*F^3 ≤ 500000000*F*A := by
      have E := Nat.mul_le_mul_left 125000000 moment
      grind
    have d : 1000*(G-M) ≤ 189*F := by omega
    have cub := Nat.pow_le_pow_left ratio 3
    rw [Nat.mul_pow,Nat.mul_pow] at cub
    have up := Nat.mul_le_mul cub d
    have up2 : (9*200^3*1000)*T^2 ≤ (8*203^3*189)*F^4 := by
      have E := Nat.mul_le_mul_left (200^3*1000) third
      grind
    have hT : T < A := by
      apply Nat.lt_of_not_ge
      intro h
      have LT : 209625997*F^3 ≤ 500000000*F*T :=
        Nat.le_trans L (Nat.mul_le_mul_left _ h)
      have sq := Nat.pow_le_pow_left LT 2
      rw [Nat.mul_pow,Nat.mul_pow] at sq
      have prod := Nat.mul_le_mul_left (9*200^3*1000) sq
      have prod2 := Nat.mul_le_mul_left (500000000^2*F^2) up2
      have C : ((9*200^3*1000)*209625997^2)*F^6 ≤
         (500000000^2*(8*203^3*189))*F^6 := by grind
      have bad := Nat.le_of_mul_le_mul_right C (Nat.pow_pos hF)
      exact (by decide : ¬ ((9*200^3*1000)*209625997^2 ≤ 500000000^2*(8*203^3*189))) bad
    omega
end Sharper
#print axioms Sharper.cubic
#print axioms Sharper.monotone
#print axioms Sharper.nearTie