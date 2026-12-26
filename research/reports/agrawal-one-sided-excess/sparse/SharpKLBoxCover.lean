import Lean
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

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
    simpa only [ceilDiv, h, ite_true, Nat.add_zero] using e.le
  · calc
      x ≤ x / d * d + d := by
        rw [Nat.mul_comm (x / d) d]
        omega
      _ = ceilDiv x d * d := by
        simp only [ceilDiv, h, ite_false, Nat.add_mul, Nat.one_mul]

theorem mul_envelope {x y xUpper yUpper scale : Nat}
    (hs : 0 < scale) (hx : x ≤ xUpper) (hy : y ≤ yUpper) :
    x*y ≤ ceilDiv (xUpper*yUpper) scale * scale :=
  le_trans (Nat.mul_le_mul hx hy) (le_ceilDiv_mul _ _ hs)

#print axioms le_ceilDiv_mul
#print axioms mul_envelope


open scoped BigOperators

theorem product_round_upper {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (X Y S : Nat) (hS : 0 < S)
    (hx : x ≤ (X : ℝ) / (S : ℝ)) (hy : y ≤ (Y : ℝ) / (S : ℝ)) :
    x*y ≤ (ceilDiv (X*Y) S : ℝ) / (S : ℝ) := by
  have hs : (0:ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hn := le_ceilDiv_mul (X*Y) S hS
  have hcross : (X:ℝ)*(Y:ℝ) ≤ (ceilDiv (X*Y) S : ℝ)*(S:ℝ) := by
    exact_mod_cast hn
  calc
    x*y ≤ ((X:ℝ)/(S:ℝ))*((Y:ℝ)/(S:ℝ)) :=
      mul_le_mul hx hy hy0 (le_trans hx0 hx)
    _ ≤ (ceilDiv (X*Y) S : ℝ)/(S:ℝ) := by
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ (mul_pos hs hs) hs).2
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcross hs.le

theorem rounded_sum_leaf {I : Type} (s : Finset I) (g f : I → ℝ)
    (G F : I → Nat) (S C : Nat) (hS : 0 < S)
    (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ (C:ℝ)/(S:ℝ))
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hf0 : ∀ i ∈ s, 0 ≤ f i)
    (hg : ∀ i ∈ s, g i ≤ (G i:ℝ)/(S:ℝ))
    (hf : ∀ i ∈ s, f i ≤ (F i:ℝ)/(S:ℝ)) :
    q * (∑ i ∈ s, g i * f i) ≤
      (ceilDiv (C * (∑ i ∈ s, ceilDiv (G i * F i) S)) S : ℝ)/(S:ℝ) := by
  have hs0 : 0 ≤ (∑ i ∈ s, g i * f i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hg0 i hi) (hf0 i hi)
  have hu : (∑ i ∈ s, g i * f i) ≤
      (((∑ i ∈ s, ceilDiv (G i * F i) S) : Nat) : ℝ)/(S:ℝ) := by
    calc
      (∑ i ∈ s, g i * f i) ≤ ∑ i ∈ s, (ceilDiv (G i * F i) S : ℝ)/(S:ℝ) :=
        Finset.sum_le_sum fun i hi => product_round_upper (hg0 i hi) (hf0 i hi)
          (G i) (F i) S hS (hg i hi) (hf i hi)
      _ = _ := by
        rw [← Finset.sum_div] <;> norm_cast
  exact product_round_upper hq0 hs0 C _ S hS hq hu

#print axioms product_round_upper
#print axioms rounded_sum_leaf

end SharpKL.Cover
