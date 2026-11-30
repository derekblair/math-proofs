import Mathlib

namespace BlockGap

/-- One extra long chord increases the winding budget by at most one.
In winding one a Hamiltonian tour can delete at most one negative
red offset. -/
theorem block_radius_lower {m k w : ℕ} (hw : 1 ≤ w) (all : m*w ≤ 3*k+1)
    (one : w=1 → m ≤ 2*k+2) : (m-1)/2 ≤ k := by
  by_cases h : w=1
  · have := one h
    omega
  · have hm : m*2 ≤ m*w := Nat.mul_le_mul_left m (by omega)
    omega

/-- Odd length uses only blue twos plus a single negative red cut. -/
theorem odd_witness_budget {m : ℕ} (h : m%2=1) : 2*((m-1)/2)+1=m := by omega

/-- Even length uses exactly one blue three, and a negative red cut. -/
theorem even_witness_budget {m : ℕ} (hm : 6 ≤ m) (h : m%2=0) :
    2 ≤ (m-1)/2 ∧ 2*(((m-1)/2)-1)+3+1=m := by omega

/-- With both seams required, at least one of the two block distances
is positive, and all of the difference belongs to those two blocks. -/
theorem product_min {k a b : ℕ} (ha : a=0 ∨ k≤a) (hb : b=0 ∨ k≤b)
    (different : 0<a+b) : k≤a+b := by omega

/-- A single edge replacement with unchanged endpoint incidence
cannot make a different edge. -/
theorem no_one_exchange {V : Type*} (a b c d : V)
    (h : ∀ x, (x=a ∨ x=b) ↔ (x=c ∨ x=d)) (hc : c≠d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases (h a).mp (Or.inl rfl) with ac | ad
  · have hd := (h d).mpr (Or.inr rfl)
    rcases hd with da | db
    · exact (hc (ac.symm.trans da.symm)).elim
    · exact Or.inl ⟨ac,db.symm⟩
  · have he := (h c).mpr (Or.inl rfl)
    rcases he with ca | cb
    · exact (hc (ca.trans ad)).elim
    · exact Or.inr ⟨ad, cb.symm⟩

#print axioms block_radius_lower
#print axioms odd_witness_budget
#print axioms even_witness_budget
#print axioms product_min
#print axioms no_one_exchange
end BlockGap
