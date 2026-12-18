import Lean
namespace GeneralWindowCoupling

def outside (a b j : Int) : Prop := j < a ∨ b < j
def contract (a b j : Int) : Int := if j < a then j else j - (b-a+1)
def expand (a b j : Int) : Int := if j < a then j else j + (b-a+1)

theorem contract_expand (a b j : Int) (h : a ≤ b) :
    contract a b (expand a b j) = j := by
  unfold contract expand
  split <;> (try split) <;> omega

theorem expand_contract (a b j : Int) (h : a ≤ b)
    (hj : outside a b j) : expand a b (contract a b j) = j := by
  unfold outside at hj
  unfold contract expand
  split <;> (try split) <;> omega

theorem expand_monotone (a b i j : Int) (h : a ≤ b) (hij : i ≤ j) :
    expand a b i ≤ expand a b j := by
  unfold expand
  split <;> (try split) <;> omega

theorem expand_outside (a b j : Int) (_h : a ≤ b) :
    outside a b (expand a b j) := by
  unfold outside expand
  split <;> omega

theorem release_deadline_exchange (r₁ r₂ d₁ d₂ i j : Int)
    (hr : r₁ ≤ r₂) (hd : d₁ ≤ d₂) (hij : i ≤ j)
    (_h1r : r₁ ≤ j) (h1d : j ≤ d₁)
    (h2r : r₂ ≤ i) (_h2d : i ≤ d₂) :
    r₁ ≤ i ∧ i ≤ d₁ ∧ r₂ ≤ j ∧ j ≤ d₂ := by omega

theorem hole_capacity (m h : Nat) (hh : h < m) :
    m - h > m - 1 - h := by omega

theorem shifted_window_arithmetic (r d i : Int) :
    (r ≤ i ∧ i+1 ≤ d) ↔ (r+1 ≤ i+1 ∧ i+2 ≤ d+1) := by omega

#print axioms contract_expand
#print axioms expand_contract
#print axioms expand_monotone
#print axioms expand_outside
#print axioms release_deadline_exchange
#print axioms hole_capacity
#print axioms shifted_window_arithmetic
end GeneralWindowCoupling
