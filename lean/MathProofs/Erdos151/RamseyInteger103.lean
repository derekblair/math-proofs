import MathProofs.Erdos151.RamseyFarkas

/-! Integer splits for the contact inequalities at 132 edges. Each bit
of a support mask indexes one of the 77 potential edge counts. -/
namespace Erdos151.Integer103

def cols := List.range 77

def row (mask : ℕ) (sign bound : ℤ) : FRow ℕ :=
  ⟨fun i => if mask.testBit i then sign else 0, bound⟩

def Holds (v : ℕ → ℤ) (r : FRow ℕ) : Prop :=
  r.bound ≤ (cols.map fun i => r.coeff i * v i).sum

/-- The integer negation of a lower bound. -/
def opposite (r : FRow ℕ) : FRow ℕ :=
  ⟨fun i => (-1) * r.coeff i, 1 - r.bound⟩

theorem cases_row (v : ℕ → ℤ) (r : FRow ℕ) :
    Holds v r ∨ Holds v (opposite r) := by
  simp only [Holds, opposite, mul_assoc, List.sum_map_mul]
  omega

def All (v : ℕ → ℤ) : List (FRow ℕ × ℤ) → Prop
  | [] => True
  | e :: es => Holds v e.1 ∧ All v es

theorem impossible (v : ℕ → ℤ) (nn : ∀ i ∈ cols, 0 ≤ v i)
    (es : List (FRow ℕ × ℤ)) (check : Farkas.check cols es = true)
    (rows : All v es) : False := by
  refine Farkas.sound cols v es nn ?_ check
  clear check
  induction es with
  | nil => simp
  | cons e es ih =>
    intro t m
    rw [All] at rows
    rcases List.mem_cons.mp m with rfl|h
    · exact rows.1
    exact ih rows.2 t h

end Erdos151.Integer103
