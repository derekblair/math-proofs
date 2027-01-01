import HasseProduct

/-! A restoring binary division digit. The comparator scans
from low to high, replacing its verdict at each unequal bit.
The divisor has one spare high bit. The subtraction uses the
fixed-width complement and the carry input of the adder. -/
namespace HasseCounting.Stack.Div

def choose (a b g : Bool) := if a = b then g else a

def cmp : Bool → Bool → List Bool → List Bool → Bool
  | a,g,b :: y,d :: z => cmp d (choose a b g) y z
  | a,g,_,_ => a || g

theorem cmp_eq (a g : Bool) (y z : List Bool) (h : z.length = y.length) :
    cmp a g y z = true ↔ value y + bit (!g) ≤ bit a + 2*value z := by
  induction y generalizing a g z with
  | nil =>
    have : z = [] := by simpa using h
    subst z
    cases a <;> cases g <;> decide
  | cons b y ih =>
    cases z with
    | nil => simp at h
    | cons d z =>
      rw [cmp,ih _ _ z (by simpa using h),value,value]
      cases a <;> cases b <;> cases g <;> simp [choose,bit] <;> omega

theorem complement (y : List Bool) :
    value (y.map (!·)) + value y + 1 = 2^y.length := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    rw [List.map_cons,value,value,List.length_cons,pow_succ']
    have h : bit (!b) + bit b = 1 := by cases b <;> rfl
    omega

theorem word_lt (y : List Bool) : value y < 2^y.length := by
  have := complement y
  omega

def subtract (q e : Bool) (y z : List Bool) := digitPass q e q (y.map (!·)) z

theorem subtract_spec (e : Bool) (y z : List Bool) (h : z.length = y.length)
    (lt : value z < value y) (fit : 2*value y ≤ 2^y.length) :
    let q := cmp e true y z
    let r := subtract q e y z
    r.length = y.length ∧ value r < value y ∧
    value r + bit q * value y = bit e + 2*value z := by
  let q := cmp e true y z
  let r := subtract q e y z
  obtain ⟨sz,k,hk⟩ := digit_spec q e q (y.map (!·)) z (by simpa using h)
  rw [List.length_map] at sz hk
  change r.length = _ at sz
  change bit e + bit q * value (y.map (!·)) + bit q + 2*value z =
    value r + 2^y.length*k at hk
  have small := word_lt r
  rw [sz] at small
  have comp := complement y
  have test : q = true ↔ value y ≤ bit e + 2*value z := by
    simpa [bit,q] using cmp_eq e true y z h
  have eb : bit e ≤ 1 := by cases e <;> decide
  change r.length = _ ∧ value r < _ ∧ value r + bit q * value y = _
  refine ⟨sz,?_⟩
  cases eq : q with
  | false =>
    rw [eq,show bit false = 0 from rfl,Nat.zero_mul] at hk
    rw [show bit false = 0 from rfl,Nat.zero_mul]
    have a := mt test.mpr (show q ≠ true by simp [eq])
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ k => rw [Nat.mul_succ] at hk; omega
  | true =>
    rw [eq,show bit true = 1 from rfl,Nat.one_mul] at hk
    rw [show bit true = 1 from rfl,Nat.one_mul]
    have a := test.mp eq
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ k =>
      rw [Nat.mul_succ] at hk
      cases k with
      | zero => rw [Nat.mul_zero] at hk; omega
      | succ k => rw [Nat.mul_succ] at hk; omega

end HasseCounting.Stack.Div
