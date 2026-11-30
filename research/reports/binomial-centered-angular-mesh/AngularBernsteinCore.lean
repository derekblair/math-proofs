
namespace AgrawalIV1
namespace ExactPoly

/-- Ascending integer coefficients. Empty lists and trailing zeros are allowed. -/
def eval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c::r, x => (c:ℝ) + x*eval r x

def add : List ℤ → List ℤ → List ℤ
  | [], r => r
  | l, [] => l
  | c::l,d::r => (c+d)::add l r

def scale (c : ℤ) (l : List ℤ) : List ℤ := l.map (fun x => c*x)

def mulLinear (a b : ℤ) (p : List ℤ) : List ℤ :=
  add (scale a p) (0::scale b p)

theorem eval_add (p q : List ℤ) (x : ℝ) :
    eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons c p ih =>
    cases q with
    | nil => simp [add,eval]
    | cons d q =>
      simp only [add,eval,Int.cast_add,ih]
      ring

theorem eval_scale (c : ℤ) (p : List ℤ) (x : ℝ) :
    eval (scale c p) x = (c:ℝ)*eval p x := by
  induction p with
  | nil => simp [scale,eval]
  | cons d p ih =>
    simp only [scale,List.map_cons,eval,Int.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem eval_mulLinear (a b : ℤ) (p : List ℤ) (x : ℝ) :
    eval (mulLinear a b p) x = ((a:ℝ)+(b:ℝ)*x)*eval p x := by
  unfold mulLinear
  rw [eval_add]
  simp only [eval,Int.cast_zero,zero_add,eval_scale]
  ring

/-- Integer-coefficient homogeneous transform for s=(a+bz)/(1+z).
The second output is the polynomial (1+z)^length. -/
def homogenize (a b : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([],[1])
  | c::r =>
    let q := homogenize a b r
    (add (scale c q.2) (mulLinear a b q.1),mulLinear 1 1 q.2)

theorem homogenize_denominator (a b : ℤ) (p : List ℤ) (z : ℝ) :
    eval (homogenize a b p).2 z = (1+z)^p.length := by
  induction p with
  | nil => norm_num [homogenize,eval]
  | cons c p ih =>
    simp only [homogenize,eval_mulLinear,ih,List.length_cons,Int.cast_one,one_mul,pow_succ]
    ring

theorem eval_homogenize (a b : ℤ) (p : List ℤ) {z : ℝ} (hz : 1+z ≠ 0) :
    (1+z)*eval (homogenize a b p).1 z =
      eval (homogenize a b p).2 z * eval p (((a:ℝ)+(b:ℝ)*z)/(1+z)) := by
  induction p with
  | nil => simp [homogenize,eval]
  | cons c p ih =>
    simp only [homogenize,eval_add,eval_scale,eval_mulLinear,eval,Int.cast_one,one_mul]
    let d := eval (homogenize a b p).2 z
    let f := eval (homogenize a b p).1 z
    let v := ((a:ℝ)+(b:ℝ)*z)/(1+z)
    have hV : (1+z)*v = (a:ℝ)+(b:ℝ)*z := by dsimp [v]; field_simp
    change (1+z)*((c:ℝ)*d+((a:ℝ)+(b:ℝ)*z)*f) =
      (1+z)*d*((c:ℝ)+v*eval p v)
    rw [← hV]
    change (1+z)*f = d*eval p v at ih
    linear_combination (1+z)*v*ih

theorem eval_nonneg {p : List ℤ} {z : ℝ} (hz : 0 ≤ z) (hp : ∀ c ∈ p, 0 ≤ c) :
    0 ≤ eval p z := by
  induction p with
  | nil => simp [eval]
  | cons c p ih =>
    unfold eval
    have hc : 0 ≤ c := hp _ (by simp)
    exact add_nonneg (by exact_mod_cast hc)
      (mul_nonneg hz (ih (fun c hc => hp c (List.mem_cons_of_mem _ hc))))

/-- A nonnegative coefficient transform checks the whole half-open real
interval, without rational sampling or an approximate root computation. -/
theorem interval_nonneg_of_homogeneous {p : List ℤ} {a b : ℤ} {x : ℝ}
    (ha : (a:ℝ) ≤ x) (hb : x < (b:ℝ))
    (hp : ∀ c ∈ (homogenize a b p).1, 0 ≤ c) :
    0 ≤ eval p x := by
  let z : ℝ := (x-(a:ℝ))/((b:ℝ)-x)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.2 ha) (sub_pos.2 hb).le
  have hz1 : 0 < 1+z := by linarith
  have he : ((a:ℝ)+(b:ℝ)*z)/(1+z)=x := by
    apply (div_eq_iff hz1.ne').2
    dsimp [z]
    field_simp [(sub_pos.mpr hb).ne']
    <;> ring
  have H := eval_homogenize a b p hz1.ne'
  rw [he,homogenize_denominator] at H
  have hN := mul_nonneg hz1.le (eval_nonneg hz hp)
  rw [H] at hN
  exact nonneg_of_mul_nonneg_right hN (pow_pos hz1 _)

def check (a b : ℤ) (p : List ℤ) : Bool :=
  (homogenize a b p).1.all (fun c => decide (0 ≤ c))

theorem interval_nonneg_of_check {p : List ℤ} {a b : ℤ} {x : ℝ}
    (ha : (a:ℝ) ≤ x) (hb : x < (b:ℝ)) (hc : check a b p = true) :
    0 ≤ eval p x := by
  apply interval_nonneg_of_homogeneous ha hb
  intro c h
  exact of_decide_eq_true ((List.all_eq_true.mp hc) c h)

#print axioms interval_nonneg_of_check
end ExactPoly
end AgrawalIV1
