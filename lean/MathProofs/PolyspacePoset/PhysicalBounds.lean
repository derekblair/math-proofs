import MathProofs.PolyspacePoset.PhysicalSimulation

/-! Polynomial prefactors for physical moves outside the
producer, maximum interpreter bits and message lengths. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

def rootBound (n : ℕ) := rootRoom n (dataLimit n)
def childBound (n : ℕ) := childRoom n (dataLimit n)
def bitBound (n : ℕ) := 4*totalRoom n+2
def moveRate (n : ℕ) := 1+2*rootBound n+streamRate n*(2*childBound n)

theorem task_poly : Poly (fun n => taskBits n (dataLimit n)) := by
  have h : Poly domainBits := (Poly.var.add (.const 1)).add (Poly.var.mul (Poly.var.add (.const 1)))
  exact ((((Poly.const 4).mul .var).add (.const 11)).add ((Poly.const 5).mul h)).add limit_poly

theorem unit_poly : Poly (fun n => unitWidth n (dataLimit n)) :=
  (task_poly.add ((Poly.const 6).mul limit_poly)).add (.const 5)

theorem root_poly : Poly rootBound := poly_rootSize.mul unit_poly

theorem child_poly : Poly childBound := poly_stepSize.mul unit_poly

theorem bits_poly : Poly bitBound :=
  ((Poly.const 4).mul (((limit_poly.add root_poly).add (depth_poly.mul child_poly)).add
    (.const 1))).add (.const 2)

theorem move_poly : Poly moveRate :=
  ((Poly.const 1).add ((Poly.const 2).mul root_poly)).add
    (stream_rate_poly.mul ((Poly.const 2).mul child_poly))

theorem move_time {n c u t : ℕ}
    (s : u ≤ 1+(2*rootBound n+c*(2*childBound n)))
    (b : ((c+t : ℕ) : ℚ) ≤ streamRate n * (24889/10000 : ℚ)^n) :
    (u : ℚ) ≤ moveRate n * (24889/10000 : ℚ)^n := by
  have h : (c : ℚ) ≤ streamRate n * (24889/10000 : ℚ)^n :=
    le_trans (by exact_mod_cast Nat.le_add_right c t) b
  have a : (1:ℚ) ≤ (24889/10000 : ℚ)^n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (1+2*(rootBound n : ℚ))+c*(2*childBound n) := by
      rw [add_assoc]
      exact_mod_cast s
    _ ≤ (1+2*(rootBound n : ℚ)) * (24889/10000 : ℚ)^n +
        (streamRate n * (24889/10000 : ℚ)^n)*(2*childBound n) :=
      add_le_add (le_mul_of_one_le_right (by positivity) a)
        (mul_le_mul_of_nonneg_right h (by positivity))
    _ = _ := by unfold moveRate; push_cast; ring

end PolyspacePoset.Store.Physical
