import Lean

namespace RadixCarry

def step (B r a : Nat) (b : Bool) : Bool := decide (B ≤ r + a + b.toNat)

def generate (B r a : Nat) : Bool := decide (B ≤ r + a)

def propagate (B r a : Nat) : Bool := decide (r + a + 1 = B)

theorem step_eq (B r a : Nat) (b : Bool) :
    step B r a b = (generate B r a || (propagate B r a && b)) := by
  cases b with
  | false => simp [step, generate]
  | true =>
    by_cases hg : B ≤ r + a
    · have hs : B ≤ r+a+1 := by omega
      simp [step, generate, hg, hs]
    · by_cases hp : r+a+1 = B
      · simp [step, generate, propagate, hg, hp]
      · have hs : ¬B ≤ r+a+1 := by omega
        simp [step, generate, propagate, hg, hp, hs]

def run : List (Bool × Bool) → Bool
  | [] => false
  | (g, p) :: xs => g || (p && run xs)

def branches : List (Bool × Bool) → Nat
  | [] => 0
  | (g, p) :: xs => g.toNat + if p then branches xs else 0

theorem branch_count (xs : List (Bool × Bool))
    (h : ∀ x ∈ xs, x.1 = true → x.2 = false) :
    branches xs = (run xs).toNat := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨g, p⟩
    have ht : ∀ x ∈ xs, x.1 = true → x.2 = false := by
      intro x hx hg
      exact h x (List.mem_cons_of_mem _ hx) hg
    have hd : g = true → p = false := h (g, p) (by simp)
    cases g <;> cases p <;> simp_all [branches, run]

theorem pack (M u v : Nat) (hu : u < M) :
    (u + M*v) % M = u ∧ (u + M*v) / M = v := by
  constructor
  · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hu, Nat.zero_add]

#print axioms step_eq
#print axioms branch_count
#print axioms pack

end RadixCarry
