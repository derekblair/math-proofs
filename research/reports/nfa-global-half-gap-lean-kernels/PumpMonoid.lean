import Mathlib

namespace GlobalGapPump

variable {M : Type*} [Monoid M]

/-- The identities extracted from three pairwise equal intervening gaps. -/
theorem buffer_gap_idempotent (e V : M)
    (h₂ : V*e=V) (h₃ : V*e*V=V) :
    V*V=V := by simpa only [h₂] using h₃

/-- Every positive-length repetition of an idempotent has the same support. -/
theorem positive_pow (e : M) (h : e*e=e) (n : ℕ) :
    e^(n+1)=e := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show n+1+1=(n+1)+1 by rfl, pow_succ, ih, h]

theorem left_context (L V : M) (h : L*V=L) (n : ℕ) :
    L*V^n=L := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, h]

theorem right_context (V R : M) (h : V*R=R) (n : ℕ) :
    V^n*R=R := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, h]

/-- Supports around any two selected variable blocks are insensitive
    to both their separation and the number of outside blocks. -/
theorem arbitrary_marked_contexts (L e V R : M)
    (hh : V*V=V) (hl : L*V=L) (hr : V*R=R)
    (he : e*V=V) (he' : V*e=V) (p q r : ℕ) :
    L*(e*V)^p=L ∧ V*(e*V)^q=V ∧ (V*e)^r*R=R := by
  rw [he, he']
  exact ⟨left_context L V hl p, left_context V V hh q, right_context V R hr r⟩

/-- Positive top-level copies remain accepted with the original support. -/
theorem total_support (L e V R : M)
    (he : V*e=V) (hl : L*e=L) (hv : L*V=L) (n : ℕ) :
    L*e*(V*e)^n*R=L*e*R := by
  rw [he, hl, left_context L V hv n]

#print axioms buffer_gap_idempotent
#print axioms positive_pow
#print axioms arbitrary_marked_contexts
#print axioms total_support
end GlobalGapPump
