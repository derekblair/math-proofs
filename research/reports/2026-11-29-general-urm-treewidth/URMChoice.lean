import Mathlib

/- A present entry may have zero mass. Only the outer none means that
no accepting history exists. R can be the integer polynomial ring. -/
namespace URMChoice
variable {R : Type} [CommRing R]

abbrev Value (R : Type) := ℤ × R

def atWeight (x : Value R) (k : ℤ) : R := if x.1 = k then x.2 else 0

def best (x y : Value R) : Value R :=
  let k := max x.1 y.1
  (k,atWeight x k + atWeight y k)

def times (x y : Value R) : Value R := (x.1 + y.1,x.2 * y.2)

theorem at_best (x y : Value R) (k : ℤ) (hx : x.1 ≤ k) (hy : y.1 ≤ k) :
    atWeight (best x y) k = atWeight x k + atWeight y k := by
  rcases (max_le hx hy).eq_or_lt with eq|lt
  · simp [atWeight,best,eq]
  · obtain ⟨l,r⟩ := max_lt_iff.mp lt
    simp [atWeight,best,lt.ne,l.ne,r.ne]

theorem best_comm (x y : Value R) : best x y = best y x := by
  simp only [best,max_comm y.1 x.1]
  rw [add_comm]

theorem best_assoc (x y z : Value R) :
    best (best x y) z = best x (best y z) := by
  let k := max (max x.1 y.1) z.1
  have hx : x.1 ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hy : y.1 ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hz : z.1 ≤ k := le_max_right _ _
  have l : (best (best x y) z).1 = k := rfl
  have r : (best x (best y z)).1 = k := (max_assoc _ _ _).symm
  refine Prod.ext (l.trans r.symm) ?_
  have eq : atWeight (best (best x y) z) k = atWeight (best x (best y z)) k := by
    rw [at_best _ _ k (max_le hx hy) hz,at_best x y k hx hy,
      at_best x _ k hx (max_le hy hz),at_best y z k hy hz,add_assoc]
  simpa only [atWeight,l,r,if_true] using eq

theorem times_assoc (x y z : Value R) :
    times (times x y) z = times x (times y z) := by
  simp [times,add_assoc,mul_assoc]

theorem times_best (x y z : Value R) :
    times x (best y z) = best (times x y) (times x z) := by
  have h : max (x.1 + y.1) (x.1 + z.1) = x.1 + max y.1 z.1 := by omega
  simp [times,best,atWeight,h,mul_add,mul_ite]

theorem best_times (x y z : Value R) :
    times (best x y) z = best (times x z) (times y z) := by
  have h : max (x.1 + z.1) (y.1 + z.1) = max x.1 y.1 + z.1 := by omega
  simp [times,best,atWeight,h,add_mul,ite_mul]

def plus : Option (Value R) → Option (Value R) → Option (Value R)
  | none, y => y
  | some x, none => some x
  | some x, some y => some (best x y)

def scale (x : Value R) (v : Option (Value R)) := v.map (times x)

theorem plus_none (v : Option (Value R)) : plus v none = v := by cases v <;> rfl

theorem plus_comm (u v : Option (Value R)) : plus u v = plus v u := by
  cases u <;> cases v <;> simp [plus,best_comm]

theorem plus_assoc (u v w : Option (Value R)) :
    plus (plus u v) w = plus u (plus v w) := by
  cases u <;> cases v <;> cases w <;> simp [plus,best_assoc]

theorem plus_swap (u v w : Option (Value R)) :
    plus u (plus v w) = plus v (plus u w) := by
  rw [← plus_assoc,plus_comm u v,plus_assoc]

theorem scale_plus (x : Value R) (u v : Option (Value R)) :
    scale x (plus u v) = plus (scale x u) (scale x v) := by
  cases u <;> cases v <;> simp [scale,plus,times_best]

theorem scale_best (x y : Value R) (v : Option (Value R)) :
    scale (best x y) v = plus (scale x v) (scale y v) := by
  cases v <;> simp [scale,plus,best_times]

theorem scale_times (x y : Value R) (v : Option (Value R)) :
    scale (times x y) v = scale x (scale y v) := by
  cases v <;> simp [scale,times_assoc]

end URMChoice
#print axioms URMChoice.at_best
#print axioms URMChoice.best_comm
#print axioms URMChoice.best_assoc
#print axioms URMChoice.times_assoc
#print axioms URMChoice.times_best
#print axioms URMChoice.best_times
#print axioms URMChoice.plus_none
#print axioms URMChoice.plus_comm
#print axioms URMChoice.plus_assoc
#print axioms URMChoice.plus_swap
#print axioms URMChoice.scale_plus
#print axioms URMChoice.scale_best
#print axioms URMChoice.scale_times
