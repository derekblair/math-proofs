import Lean
import Mathlib.Basic.Real.Basic

namespace SharpKL.Cover

structure Box where
  pLo : Nat
  pHi : Nat
  aLo : Nat
  aHi : Nat
  deriving DecidableEq, Repr

inductive Tree where
  | leaf
  | splitP (cut : Nat) (left right : Tree)
  | splitA (cut : Nat) (left right : Tree)

def check (leafOK : Box → Bool) : Tree → Box → Bool
  | .leaf, b => leafOK b
  | .splitP m l r, b =>
      check leafOK l {b with pHi := m} && check leafOK r {b with pLo := m}
  | .splitA m l r, b =>
      check leafOK l {b with aHi := m} && check leafOK r {b with aLo := m}

section Sound

variable {Point : Type} (lower : Nat → Point → Prop) (upper : Point → Nat → Prop)

def contains (b : Box) (p a : Point) : Prop :=
  lower b.pLo p ∧ upper p b.pHi ∧ lower b.aLo a ∧ upper a b.aHi

/-- The interval semantics may be on reals, rationals or integer coordinates. -/
theorem sound
    (closedCut : ∀ m x, lower m x ∨ upper x m)
    (leafOK : Box → Bool) (target : Point → Point → Prop)
    (leafSound : ∀ b p a, leafOK b = true → contains lower upper b p a → target p a)
    (t : Tree) (b : Box) (p a : Point) (pass : check leafOK t b = true)
    (inside : contains lower upper b p a) : target p a := by
  induction t generalizing b with
  | leaf => exact leafSound b p a pass inside
  | splitP m l r hl hr =>
      simp only [check, Bool.and_eq_true] at pass
      rcases inside with ⟨pL, pH, aL, aH⟩
      rcases closedCut m p with cutR | cutL
      · exact hr _ pass.2 ⟨cutR, pH, aL, aH⟩
      · exact hl _ pass.1 ⟨pL, cutL, aL, aH⟩
  | splitA m l r hl hr =>
      simp only [check, Bool.and_eq_true] at pass
      rcases inside with ⟨pL, pH, aL, aH⟩
      rcases closedCut m a with cutR | cutL
      · exact hr _ pass.2 ⟨pL, pH, cutR, aH⟩
      · exact hl _ pass.1 ⟨pL, pH, aL, cutL⟩

end Sound

theorem strict_budget : 735 * 272 < 2 * 100 * 1000 := by decide

#print axioms sound
#print axioms strict_budget


theorem soundScaledReal (scale : Nat) (leafOK : Box → Bool) (target : ℝ → ℝ → Prop)
    (leafSound : ∀ b p a, leafOK b = true →
      contains (fun m (x : ℝ) => (m : ℝ) / (scale : ℝ) ≤ x)
        (fun (x : ℝ) m => x ≤ (m : ℝ) / (scale : ℝ)) b p a → target p a)
    (t : Tree) (b : Box) (p a : ℝ) (pass : check leafOK t b = true)
    (inside : contains (fun m (x : ℝ) => (m : ℝ) / (scale : ℝ) ≤ x)
        (fun (x : ℝ) m => x ≤ (m : ℝ) / (scale : ℝ)) b p a) : target p a := by
  exact sound _ _ (fun _ _ => le_total _ _) leafOK target leafSound t b p a pass inside

#print axioms soundScaledReal

def ceilDiv (x d : Nat) : Nat :=
  x / d + if x % d = 0 then 0 else 1

theorem le_ceilDiv_mul (x d : Nat) (hd : 0 < d) : x ≤ ceilDiv x d * d := by
  have hdv := Nat.mod_add_div x d
  have hlt := Nat.mod_lt x hd
  by_cases h : x % d = 0
  · have e : x = x / d * d := by
      simpa [h, Nat.mul_comm] using hdv.symm
    simpa only [ceilDiv, h, if_true, Nat.add_zero] using e.le
  · calc
      x ≤ x / d * d + d := by
        rw [Nat.mul_comm (x / d) d]
        omega
      _ = ceilDiv x d * d := by
        simp only [ceilDiv, h, if_false, Nat.add_mul, Nat.one_mul]

theorem mul_envelope {x y xUpper yUpper scale : Nat}
    (hs : 0 < scale) (hx : x ≤ xUpper) (hy : y ≤ yUpper) :
    x*y ≤ ceilDiv (xUpper*yUpper) scale * scale :=
  le_trans (Nat.mul_le_mul hx hy) (le_ceilDiv_mul _ _ hs)

#print axioms le_ceilDiv_mul
#print axioms mul_envelope

end SharpKL.Cover
