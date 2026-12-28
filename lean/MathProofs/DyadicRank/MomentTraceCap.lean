import MathProofs.DyadicRank.MomentShoreAllowance

/-! In a proper split the blank coordinates cost no choices. A
single active role never makes a proper split. The worst path pays
one factor for each remaining arity from k down to two. -/
namespace DyadicRank.MomentTrace

def degree (a : ℕ) := a*(a+1)/2 - 1

def extra (a : ℕ) := if a = 0 then 0 else a+1

def factor (q a : ℕ) := (q+q+1)^extra a

def scale (k : ℕ) := 1+6*2^k

def cap (k q d a : ℕ) := 2^d * (scale k * (d+1))^a * (q+q+1)^degree a

theorem degree_succ (a : ℕ) : degree (a+1) = degree a + extra a := by
  cases a with
  | zero => decide
  | succ b =>
    rw [extra,ite_eq_right (Nat.succ_ne_zero _)]
    unfold degree
    have h : (b+1)*(b+1+1) ≥ 2 := Nat.mul_le_mul (Nat.succ_pos b)
      (Nat.succ_le_succ (Nat.succ_pos b))
    rw [show (b+1+1)*(b+1+1+1) = (b+1)*(b+1+1) + 2*(b+1+1) by ring]
    omega

theorem cap_pos (k q d a : ℕ) : 1 ≤ cap k q d a := by
  change 0 < cap k q d a
  unfold cap scale
  positivity

theorem factor_pos (q a : ℕ) : 1 ≤ factor q a := by
  change 0 < factor q a
  unfold factor
  positivity

theorem cap_mono (k q d : ℕ) {a b : ℕ} (h : a ≤ b) : cap k q d a ≤ cap k q d b := by
  have he : degree a ≤ degree b :=
    Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))) _
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by unfold scale; positivity) h))
    (Nat.pow_le_pow_right (Nat.succ_pos _) he)

theorem cap_leaf (k q : ℕ) {a : ℕ} (ha : 0 < a) : 6 ≤ cap k q 0 a := by
  refine le_trans ?_ (cap_mono k q 0 ha)
  have hp : 0 < (2:ℕ)^k := by positivity
  simp only [cap,show degree 1 = 0 by decide,pow_zero,pow_one,Nat.mul_one,Nat.one_mul,scale]
  omega

theorem cap_step (k q d a : ℕ) :
    2 * cap k q d (a+1) + scale k * factor q a * cap k q d a ≤
      cap k q (d+1) (a+1) := by
  let x := scale k * (d+1)
  let z := (q+q+1)^degree (a+1)
  have he : (q+q+1)^degree (a+1) = (q+q+1)^degree a * factor q a := by
    unfold factor
    rw [degree_succ,pow_add]
  calc
    _ ≤ 2*2^d*(x+scale k)*x^a*z := by
      refine (Nat.le_add_right _ (scale k * factor q a * cap k q d a)).trans_eq ?_
      dsimp only [cap,x,z]
      rw [he,pow_succ _ a]
      ring
    _ ≤ 2*2^d*(x+scale k)*(x+scale k)^a*z := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))
    _ = _ := by
      rw [cap,pow_succ 2 d,Nat.mul_succ (scale k) (d+1),pow_succ _ a]
      dsimp only [x,z]
      ring

end DyadicRank.MomentTrace
