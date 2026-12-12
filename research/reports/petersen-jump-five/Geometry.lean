import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

namespace PetersenFiveGeometry

/-- Once both terminal columns are in the smaller half, the far side contains
at least 35 untouched consecutive columns. -/
theorem untouched_interval {n q : Nat} (hn : 71 ≤ n) (hq : q ≤ n / 2) :
    q + 35 < n := by omega

theorem contracted_order {n : Nat} (h : 71 ≤ n) :
    12 ≤ n-30 ∧ n-30 < n ∧ (n-30)%2 = n%2 := by omega

theorem terminal_color {i : Nat} (hi : 35 ≤ i) (layer : Nat) :
    (i-30+layer)%2 = (i+layer)%2 := by omega

/-- For exterior vertices an edge of length at most five cannot wrap
across a stripped interval of at least five columns. -/
theorem no_exterior_wrap {n i j k : Nat} (hi : i<n) (hj : 5 ≤ j)
    (hj' : j<n) (hk : k ≤ 5) : (i+k)%n=j ↔ i+k=j := by
  by_cases h : i+k<n
  · rw [Nat.mod_eq_of_lt h]
  · have hs : i+k-n<n := by omega
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ i+k), Nat.mod_eq_of_lt hs]
    omega

theorem exterior_step {n i j k : Nat} (hn : 71 ≤ n) (hi : 35 ≤ i)
    (hj : 35 ≤ j) (hin : i<n) (hjn : j<n) (hk : k ≤ 5) :
    (i+k)%n=j ↔ (i-30+k)%(n-30)=j-30 := by
  rw [no_exterior_wrap hin (by omega : 5 ≤ j) hjn hk]
  rw [no_exterior_wrap (by omega : i-30<n-30) (by omega : 5 ≤ j-30)
    (by omega : j-30<n-30) hk]
  omega

theorem left_inner_ports {n j : Nat} (hn : 71 ≤ n) (hj : j<5) :
    (n-5+j+5)%n=j ∧ ((n-30)-5+j+5)%(n-30)=j ∧
    (n-5+j)-30=(n-30)-5+j := by
  have e : n-5+j+5=n+j := by omega
  have f : n-30-5+j+5=(n-30)+j := by omega
  have m1 : (n+j)%n=j := by
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have m2 : (n-30+j)%(n-30)=j := by
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [e,f,m1,m2]
  omega

theorem right_inner_ports {n j : Nat} (hn : 71 ≤ n) (hj : j<5) :
    (35-5+j+5)%n=35+j ∧ (j+5)%(n-30)=5+j ∧ (35+j)-30=5+j := by
  rw [Nat.mod_eq_of_lt (by omega : 35-5+j+5<n),
      Nat.mod_eq_of_lt (by omega : j+5<n-30)]
  omega

theorem finite_base_and_step {P : Nat → Prop}
    (base : ∀ n, 12 ≤ n → n ≤ 70 → P n)
    (extend : ∀ n, 71 ≤ n → P (n-30) → P n) :
    ∀ n, 12 ≤ n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    by_cases hl : n ≤ 70
    · exact base n h hl
    · have hn : 71 ≤ n := by omega
      obtain ⟨ho,hs,_⟩ := contracted_order hn
      exact extend n hn (ih (n-30) hs ho)

#print axioms untouched_interval
#print axioms exterior_step
#print axioms left_inner_ports
#print axioms right_inner_ports
#print axioms finite_base_and_step
end PetersenFiveGeometry
