import Mathlib

namespace MixedRadixLift

/-- Exponents obtained by x_i = t^(base^i), in low-digit order. -/
def pack (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::as => a+base*pack base as

theorem injective_digits {base : ℕ} (hb : 0<base) {a b : List ℕ}
    (hlen : a.length=b.length)
    (ha : ∀ x ∈ a, x<base) (hc : ∀ x ∈ b, x<base)
    (h : pack base a=pack base b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hx : x<base := ha x List.mem_cons_self
      have hy : y<base := hc y List.mem_cons_self
      have e : x+base*pack base xs=y+base*pack base ys := h
      have er := congrArg (fun n : ℕ => n % base) e
      have hxy : x=y := by
        simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using er
      have tail : pack base xs=pack base ys := by
        apply Nat.eq_of_mul_eq_mul_left hb
        rw [hxy] at e
        exact Nat.add_left_cancel e
      have d : xs=ys := ih (by simpa using hlen)
        (fun z hz => ha z (List.mem_cons_of_mem x hz))
        (fun z hz => hc z (List.mem_cons_of_mem y hz)) tail
      simp [hxy,d]

#print axioms injective_digits
end MixedRadixLift
