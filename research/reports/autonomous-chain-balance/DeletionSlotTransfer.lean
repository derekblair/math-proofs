import Std
theorem centered_slots (k l w z t u : Int)
    (hk : 0 ≤ k) (hl : 0 ≤ l)
    (ha : w^2 ≤ k*t) (hb : z^2 ≤ l*u) :
    ((k+l)*w-k*(w+z))^2 ≤ ((k+l)*(t+u)-(w+z)^2)*k*l := by
  have h1 := Int.mul_nonneg (Int.mul_nonneg hl (Int.add_nonneg hk hl)) (Int.sub_nonneg.mpr ha)
  have h2 := Int.mul_nonneg (Int.mul_nonneg hk (Int.add_nonneg hk hl)) (Int.sub_nonneg.mpr hb)
  grind
theorem slot_floor (k l w z : Int) (ha : k ≤ w) (hb : l ≤ z)
    (h1 : w+z ≤ 3*k) (h2 : w+z ≤ 3*l) :
    w+z ≤ 3*w ∧ w+z ≤ 3*z := by omega
#print axioms centered_slots
#print axioms slot_floor
def slotSum : List Int → Int
  | [] => 0
  | x :: xs => x + slotSum xs
def slotSquares : List Int → Int
  | [] => 0
  | x :: xs => x^2 + slotSquares xs
theorem list_cauchy (xs : List Int) :
    slotSum xs ^ 2 ≤ (xs.length : Int) * slotSquares xs := by
  induction xs with
  | nil => simp [slotSum,slotSquares]
  | cons x xs ih =>
    cases xs with
    | nil => simp [slotSum,slotSquares]
    | cons y ys =>
      let n : Int := ((y :: ys).length : Int)
      let w := slotSum (y :: ys)
      let t := slotSquares (y :: ys)
      have hn : 0 < n := by simp [n]
      have h : 0 ≤ n*t-w^2 := Int.sub_nonneg.mpr ih
      have h1 := Int.mul_nonneg (Int.le_of_lt (show 0 < n+1 by omega)) h
      have h2 : 0 ≤ (n*x-w)^2 := Int.sq_nonneg (n*x-w)
      have identity (n x w t : Int) : n*((n+1)*(x^2+t)-(x+w)^2) = (n+1)*(n*t-w^2)+(n*x-w)^2 := by grind
      have h3 : 0 ≤ n*((n+1)*(x^2+t)-(x+w)^2) := by
        rw [identity]
        exact Int.add_nonneg h1 h2
      have h4 : 0 ≤ (n+1)*(x^2+t)-(x+w)^2 := by
        exact Int.nonneg_of_mul_nonneg_right h3 hn
      simpa [slotSum,slotSquares,n,w,t,Int.add_comm,Int.add_assoc] using Int.sub_nonneg.mp h4
#print axioms list_cauchy

theorem squared_bound (d m : Int) (hm : 0 ≤ m) (h : d^2 ≤ m^2) :
    -m ≤ d ∧ d ≤ m := by
  constructor
  · by_cases hn : -m ≤ d
    · exact hn
    · exfalso
      have h1 : 0 < -d-m := by omega
      have h2 : 0 < -d+m := by omega
      have hh := Int.mul_pos h1 h2
      grind
  · by_cases hn : d ≤ m
    · exact hn
    · exfalso
      have h1 : 0 < d-m := by omega
      have h2 : 0 < d+m := by omega
      have hh := Int.mul_pos h1 h2
      grind
theorem transfer_variance (N S k w m D : Int)
    (hN : 0 < N) (hS : 0 ≤ S) (hm : 0 ≤ m)
    (h1 : m ≤ 3*k-N) (h2 : m ≤ 2*N-3*k)
    (hc : (N*w-k*S)^2 ≤ D)
    (hv : 9*D ≤ m^2*S^2) :
    S ≤ 3*w ∧ 3*w ≤ 2*S := by
  have hs : 0 ≤ m*S := Int.mul_nonneg hm hS
  have hh : (3*(N*w-k*S))^2 ≤ (m*S)^2 := by grind
  have hb := squared_bound (3*(N*w-k*S)) (m*S) hs hh
  have ha := Int.mul_nonneg (Int.sub_nonneg.mpr h1) hS
  have hz := Int.mul_nonneg (Int.sub_nonneg.mpr h2) hS
  have hg1 : 0 ≤ N*(3*w-S) := by grind
  have hg2 : 0 ≤ N*(2*S-3*w) := by grind
  have h3 := Int.nonneg_of_mul_nonneg_right hg1 hN
  have h4 := Int.nonneg_of_mul_nonneg_right hg2 hN
  omega
#print axioms transfer_variance

def slotDeficit (d : Int) : List Int → Int
  | [] => 0
  | x :: xs => max 0 (d-x) + slotDeficit d xs
def slotSurplus (d : Int) : List Int → Int
  | [] => 0
  | x :: xs => max 0 (x-d) + slotSurplus d xs
theorem threshold_lower (d : Int) (xs : List Int) :
    (xs.length : Int)*d-slotDeficit d xs ≤ slotSum xs := by
  induction xs with
  | nil => simp [slotDeficit,slotSum]
  | cons x xs ih =>
    simp only [List.length_cons,Int.natCast_add,Int.cast_ofNat_Int,slotDeficit,slotSum]
    have h : d-x ≤ max 0 (d-x) := by omega
    grind
theorem threshold_upper (d : Int) (xs : List Int) :
    slotSum xs ≤ (xs.length : Int)*d+slotSurplus d xs := by
  induction xs with
  | nil => simp [slotSurplus,slotSum]
  | cons x xs ih =>
    simp only [List.length_cons,Int.natCast_add,Int.cast_ofNat_Int,slotSurplus,slotSum]
    have h : x-d ≤ max 0 (x-d) := by omega
    grind
#print axioms threshold_lower
#print axioms threshold_upper

theorem deficit_nonneg (d : Int) (xs : List Int) : 0 ≤ slotDeficit d xs := by
  induction xs with
  | nil => simp [slotDeficit]
  | cons x xs ih =>
    simp only [slotDeficit]
    omega
theorem surplus_nonneg (d : Int) (xs : List Int) : 0 ≤ slotSurplus d xs := by
  induction xs with
  | nil => simp [slotSurplus]
  | cons x xs ih =>
    simp only [slotSurplus]
    omega
theorem quantile_transfer (a b : List Int) (d e : Int)
    (lo : slotSum a + slotSum b ≤
      3*((a.length : Int)*d-slotDeficit d a-slotDeficit d b))
    (hi : 3*((a.length : Int)*e+slotSurplus e a+slotSurplus e b)
      ≤ 2*(slotSum a+slotSum b)) :
    slotSum a+slotSum b ≤ 3*slotSum a ∧
    3*slotSum a ≤ 2*(slotSum a+slotSum b) := by
  have h1 := threshold_lower d a
  have h2 := threshold_upper e a
  have h3 := deficit_nonneg d b
  have h4 := surplus_nonneg e b
  omega
#print axioms quantile_transfer
