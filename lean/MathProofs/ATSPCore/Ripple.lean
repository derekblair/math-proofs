import MathProofs.ATSPCore.Assembler
import MathProofs.ATSPCore.Unit

/-! Generate a concrete Boolean expression for each signed sum bit.
Every carry contains just one copy of the preceding carry. -/
namespace ATSPCore.Emit
open Circuit
variable {I O : Type} {b k n m : ℕ}

namespace Form
def neg (a : Form I) := gate (fun u _ => !u) a low
def both (a d : Form I) := gate (fun u v => u && v) a d
def either (a d : Form I) := gate (fun u v => u || v) a d

abbrev Bus (I : Type) := ℕ → Form I

def cin (u v : Bus I) : Bus I
  | 0 => low
  | i+1 => either (both (u i) (v i)) (both (either (u i) (v i)) (cin u v i))

def add (u v : Bus I) (i : ℕ) :=
  gate (fun a b => a != !b) (gate (fun a b => a == b) (u i) (v i)) (cin u v i)

def one : Bus I := fun i => gate (fun _ _ => decide (i = 0)) low low

structure Reads (x : I → Bool) (u : Bus I) (z : ℤ) (n k : ℕ) : Prop where
  bit : ∀ i < n, (u i).val x = true ↔ digit z i
  bound : ∀ i < n, (u i).size ≤ k

variable {x : I → Bool} {u v : Bus I} {a d : ℤ} {t : ℕ}

theorem Reads.cin (h : Reads x u a n k) (g : Reads x v d n m) (i : ℕ) (e : i ≤ n) :
    ((Form.cin u v i).val x = true ↔ carry a d i) ∧
    (Form.cin u v i).size ≤ 1+i*(2*(k+m)+4) := by
  induction i with
  | zero => simp [Form.cin,carry,val,tail,size]
  | succ i ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    constructor
    · simp only [Form.cin,either,both,val,Bool.or_eq_true,Bool.and_eq_true,
        h.bit i e,g.bit i e,p,carry_step]
    simp only [Form.cin,either,both,size,Nat.succ_mul i]
    have := h.bound i e
    have := g.bound i e
    omega

theorem Reads.add (h : Reads x u a n k) (g : Reads x v d n m) :
    Reads x (Form.add u v) (a+d) n (addCost n k m) := by
  constructor
  · intro i hi
    rw [sum_bit,← h.bit i hi,← g.bit i hi,← (h.cin g i hi.le).1]
    simp only [Form.add,val]
    cases (u i).val x <;> cases (v i).val x <;> cases (Form.cin u v i).val x <;> decide
  intro i hi
  have := (h.cin g i hi.le).2
  have := h.bound i hi
  have := g.bound i hi
  have := Nat.mul_le_mul_right (2*(k+m)+4) hi.le
  simp only [Form.add,size,addCost]
  omega

theorem Reads.inv (h : Reads x u a n k) : Reads x (fun i => neg (u i)) (-1-a) n (k+1) := by
  constructor
  · intro i hi
    rw [complement,← h.bit i hi]
    simp [neg,val]
  exact fun i hi => Nat.succ_le_succ (h.bound i hi)

theorem reads_one (x : I → Bool) (n : ℕ) : Reads x one 1 n 1 := by
  refine ⟨fun i _ => ?_,fun _ _ => le_rfl⟩
  simp only [one,val,decide_eq_true_eq]
  cases i with
  | zero => simp [digit,tail]
  | succ i =>
    have t : tail 1 (i+1) = 0 := by
      unfold tail
      exact Int.ediv_eq_zero_of_lt (by decide) (by
        have h : 0 < (2:ℤ)^i := by positivity
        rw [pow_succ]; omega)
    simp [digit,t]

end Form

end ATSPCore.Emit
