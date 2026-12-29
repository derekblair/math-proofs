import MathProofs.DyadicRank.StoredBuildBank

/-! Each saved coordinate is charged once, before tuple expansion. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape Tape.Formula Tape.Ram
variable {n j R : ℕ} {I : Type} {s t : Finset (Fin n)}
variable {a : Fin j → Col n I} {c : Fin n → ℕ}

def toll (s t : Finset (Fin n)) (c : Fin n → ℕ) : Place s t → ℕ
  | .inl x => c (vertex s x)
  | .inr y => c (vertex t y)

theorem part_spec (hc : ∀ x, 1 ≤ c x) (ha : ∀ i, Fits c (a i)) (i : Fin j) (k : ℕ)
    (b : Bool) (u : Place s t) :
    SimpleFormula (part s t (a i) k b u) ∧ (part s t (a i) k b u).size ≤ toll s t c u := by
  cases b <;> cases u with
  | inl x =>
    first | exact (pick_spec hc (ha i) k (vertex s x)).1 | exact ⟨Or.inl rfl,hc _⟩
  | inr y =>
    first | exact (pick_spec hc (ha i) k (vertex t y)).2 | exact ⟨Or.inl rfl,hc _⟩

theorem bank_simple (hc : ∀ x, 1 ≤ c x) (ha : ∀ i, Fits c (a i)) (u : Cells s t j R) :
    SimpleFormula (bank s t R a u) :=
  (part_spec (s := s) (t := t) hc ha _ _ _ _).1

theorem bank_side (hc : ∀ x, 1 ≤ c x) (ha : ∀ i, Fits c (a i)) (b : Bool) :
    (∑ z, (bank s t R a (b,z)).size) ≤ ((∑ x ∈ s, c x)+(∑ y ∈ t, c y))*(j*R) := by
  rw [← Equiv.sum_comp (pack s t j R),Fintype.sum_prod_type]
  have ht : (∑ u, toll s t c u) = (∑ x ∈ s, c x)+(∑ y ∈ t, c y) := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (vertex_sum s c) (vertex_sum t c)
  rw [← ht,sum_mul]
  refine sum_le_sum fun u _ => ?_
  calc
    _ ≤ ∑ _z : Fin j × Fin R, toll s t c u := by
      refine sum_le_sum fun z _ => ?_
      simp only [bank,Equiv.symm_apply_apply]
      exact (part_spec hc ha z.1 z.2.val b u).2
    _ = _ := by rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Nat.nsmul_eq_mul,mul_comm]

theorem bank_size (hc : ∀ x, 1 ≤ c x) (ha : ∀ i, Fits c (a i)) :
    (∑ z, (bank s t R a z).size) ≤ ((∑ x ∈ s, c x)+(∑ y ∈ t, c y))*(2*j*R) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  exact (Nat.add_le_add (bank_side hc ha _) (bank_side hc ha _)).trans_eq (by ring)

end DyadicRank.StoredBuild
