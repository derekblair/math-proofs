import Mathlib

namespace EndpointArithmetic

def ones : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 1 else 0) + ones bs

def double : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a::b::bs => (if a && b then 1 else 0) + double (b::bs)

def first : List Bool → ℕ
  | [] => 0
  | a::_ => if a then 1 else 0

theorem adjacent_count (w : List Bool) :
    2*ones w ≤ w.length+double w+first w := by
  induction w with
  | nil => decide
  | cons a w ih =>
    cases w with
    | nil => cases a <;> decide
    | cons b w =>
      cases a <;> cases b <;>
        simp [ones,double,first] at ih ⊢ <;> omega

theorem first_le_one (w : List Bool) : first w ≤ 1 := by
  cases w with
  | nil => decide
  | cons a w => cases a <;> simp [first]

theorem no_adjacent_capacity (w : List Bool) (h : double w=0) :
    2*ones w ≤ w.length+1 := by
  have H := adjacent_count w
  have F := first_le_one w
  omega

def singletons : List ℕ → ℕ
  | [] => 0
  | a::xs => (if a=1 then 1 else 0)+singletons xs

theorem singleton_bound (w : List ℕ) (h : ∀ z ∈ w, 1≤z) :
    2*w.length ≤ w.sum+singletons w := by
  induction w with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh := ih (fun z hz => h z (by simp [hz]))
    by_cases he : x=1 <;> simp [singletons,he] <;> omega

theorem charge_band (R A B M J : ℕ)
    (h₁ : 2*R≤A+B+M) (h₂ : 2*A≤R+1+J) :
    3*R≤2*(M+J)+2*B+1 := by omega

theorem enough_bonds (R L m s C : ℕ)
    (h₁ : R + L + 3 = m) (h₂ : 3 * (R + L) ≤ 2 * C + 4 * s + 2)
    (h₃ : 2 * s + 4 ≤ m) :
    s < C := by omega

theorem two_bands (R L s : ℕ) (hr : 3*R≤2*s+1) (hl : 3*L≤2*s+1) :
    R + L + 3 ≤ 2 * ((2*s+1)/3) + 3 := by
  have hR : R ≤ (2*s+1)/3 := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2 (by omega)
  have hL : L ≤ (2*s+1)/3 := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2 (by omega)
  omega

#print axioms adjacent_count
#print axioms no_adjacent_capacity
#print axioms singleton_bound
#print axioms charge_band
#print axioms enough_bonds
#print axioms two_bands
end EndpointArithmetic
