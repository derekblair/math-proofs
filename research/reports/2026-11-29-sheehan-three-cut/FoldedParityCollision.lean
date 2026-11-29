import Mathlib.Tactic

namespace FoldedParityCollision

def fold (s : ℕ) (x : Fin (2*s)) : Fin s :=
  ⟨min x.val (2*s - 1 - x.val), by
    have hx := x.isLt
    rw [min_def]
    split <;> omega⟩

theorem fold_eq {s : ℕ} (x y : Fin (2*s)) (h : fold s x = fold s y) :
    x = y ∨ x.val+y.val = 2*s-1 := by
  have hx := x.isLt
  have hy := y.isLt
  have e := congrArg Fin.val h
  change min x.val (2*s-1-x.val) = min y.val (2*s-1-y.val) at e
  rw [min_def, min_def] at e
  split at e <;> split at e
  all_goals first | (right; omega) | (left; apply Fin.ext; omega)

theorem folding_pigeonhole {n s : ℕ} (hn : s<n) (P : Fin n → Fin (2*s)) :
    ∃ i j : Fin n, i ≠ j ∧
      (P i = P j ∨ (P i).val+(P j).val = 2*s-1) := by
  classical
  have h : ¬ Function.Injective (fun i => fold s (P i)) := by
    intro hi
    have hcard := Fintype.card_le_of_injective _ hi
    simpa using (Nat.not_le_of_lt hn) (by simpa using hcard)
  rw [Function.Injective] at h
  push Not at h
  obtain ⟨a,b,e,ne⟩ := h
  exact ⟨a,b,ne,fold_eq _ _ e⟩

theorem triangleSmall (k : Fin 4) : 2^k.val < 3*(k.val+1) := by
  fin_cases k <;> decide

#print axioms fold_eq
#print axioms folding_pigeonhole
#print axioms triangleSmall
end FoldedParityCollision
