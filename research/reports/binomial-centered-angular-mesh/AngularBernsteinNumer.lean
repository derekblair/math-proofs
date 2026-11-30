namespace AgrawalIV1
namespace ExactPoly

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c::r, q => add (scale c q) (0::mul r q)

theorem eval_mul (p q : List ℤ) (x : ℝ) : eval (mul p q) x = eval p x*eval q x := by
  induction p with
  | nil => simp [mul,eval]
  | cons c p ih =>
    simp only [mul,eval_add,eval_scale,eval,Int.cast_zero,zero_add,ih]
    ring

def quarticPowerCore : ℕ → List ℤ
  | 0 => [1]
  | n+1 => mul [6,-2,-1] (quarticPowerCore n)

theorem quarticPowerCore_eval (n : ℕ) (x : ℝ) :
    eval (quarticPowerCore n) x = (6-2*x-x^2)^n := by
  induction n with
  | zero => norm_num [quarticPowerCore,eval]
  | succ n ih =>
    simp only [quarticPowerCore,eval_mul,ih,pow_succ]
    have h : eval [6,-2,-1] x = 6-2*x-x^2 := by norm_num [eval]; ring
    rw [h]
    ring

/-- Common positive denominator selected for all integrated Taylor coefficients. -/
def angularDen (N : ℕ) : ℕ :=
  3^N * N.factorial * ((List.range (4*N+1)).foldl (fun d j => Nat.lcm d (j+1)) 1)

def angularMomentNumer (D j : ℕ) : ℤ :=
  ((quarticPowerCore j).zipIdx).foldl
    (fun acc (c,i) => acc+c*(D/(3^j*j.factorial*(2*j+i+1)):ℕ)) 0

def angularTaylorNumer (N : ℕ) : List ℤ :=
  (List.range (N+1)).map (fun j => (-1:ℤ)^j * angularMomentNumer (angularDen N) j)

/-- Scaled residual: positive constant minus s times the squared integrated
Taylor upper polynomial. The scaling is 250000 times the common denominator squared. -/
def angularResidualNumer (N : ℕ) : List ℤ :=
  let p := angularTaylorNumer N
  (132037*(angularDen N:ℤ)^2)::scale (-250000) (mul p p)

theorem angularResidualNumer_eval (N : ℕ) (s : ℝ) :
    eval (angularResidualNumer N) s =
      132037*(angularDen N:ℝ)^2 - 250000*s*(eval (angularTaylorNumer N) s)^2 := by
  unfold angularResidualNumer
  simp only [eval,eval_scale,eval_mul,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,
    Int.cast_neg]
  ring

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem angular_boxes_0_2 : check 0 2 (angularResidualNumer 16) = true := by
  decide +kernel

theorem angular_boxes_2_4 : check 2 4 (angularResidualNumer 16) = true := by
  decide +kernel

theorem angular_boxes_4_9 : check 4 9 (angularResidualNumer 30) = true := by
  decide +kernel

theorem angular_boxes_9_16 : check 9 16 (angularResidualNumer 48) = true := by
  decide +kernel

theorem angular_boxes_16_25 : check 16 25 (angularResidualNumer 72) = true := by
  decide +kernel

#print axioms angular_boxes_4_9
#print axioms angular_boxes_9_16
#print axioms angular_boxes_16_25

#print axioms angular_boxes_0_2
#print axioms angular_boxes_2_4
end ExactPoly
end AgrawalIV1
