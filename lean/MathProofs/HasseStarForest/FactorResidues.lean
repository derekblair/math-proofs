import MathProofs.HasseStarForest.IntervalFactorClique

namespace IntervalFactorClique
open scoped Classical
noncomputable section

variable {V F : Type*} (A : V → Type*) (scope : F → Finset V)
  {p : ℕ} [NeZero p] (w : (i : F) → Local A scope i → ZMod p)

def copies (i : F) (l : Local A scope i) : ℕ := (w i l).val

/-- Taking the least residue as the number of distinguishable copies preserves
the factor partition function modulo the modulus, including zero weights. -/
theorem residue_count [Fintype F] [Fintype ((v : V) → A v)]
    (covers : ∀ v, ∃ i, v ∈ scope i) :
    (Nat.card (ColoredClique A scope (copies A scope w)) : ZMod p) =
      ∑ x : ((v : V) → A v), ∏ i, w i (restrict A scope x i) := by
  rw [weighted_count A scope _ covers]
  simp [copies]

abbrev Vertices := Σ i : F, Σ l : Local A scope i, Fin (copies A scope w i l)

/-- A uniform bound on the total number of local tuple copies. -/
theorem vertex_bound [Fintype F] [∀ v, Fintype (A v)] {n : ℕ}
    (domains : ∀ v, Fintype.card (A v) ≤ n + 1)
    (arity : ∀ i, (scope i).card ≤ 3) :
    Nat.card (Vertices A scope w) ≤ Fintype.card F * ((n + 1)^3 * (p - 1)) := by
  let (i : F) : Fintype (Local A scope i) := by unfold Local; infer_instance
  unfold Vertices
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply le_trans (Finset.sum_le_sum (g := fun _ => (n + 1)^3 * (p - 1)) ?_) (by simp)
  intro i _
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _l : Local A scope i, (p - 1) := by
      apply Finset.sum_le_sum
      intro l _
      rw [Fintype.card_fin]
      exact Nat.le_sub_one_of_lt (ZMod.val_lt _)
    _ = Fintype.card (Local A scope i) * (p - 1) := by simp
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      unfold Local
      rw [Fintype.card_pi]
      calc
        _ ≤ ∏ _v : {v // v ∈ scope i}, (n + 1) :=
          Finset.prod_le_prod fun v _ => domains v.val
        _ = (n + 1) ^ (scope i).card := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (arity i)

end
end IntervalFactorClique
