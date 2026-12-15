import MathProofs.ATSPCore.Recognition

/-! A strictly decreasing sequence of sets of starting vertices
has at most |S| strict steps. Clamp binary depth limits before search. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical
variable {V I : Type} (E : V → V → Prop) (S : Finset V)

lemma starts_sub (k : ℕ) : starts E S (k+1) ⊆ starts E S k := by
  induction k with
  | zero => exact filter_subset _ _
  | succ k ih =>
    intro x hx
    obtain ⟨hs,v,hv,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs,v,ih hv,he⟩

lemma starts_drop (k : ℕ) :
    starts E S (k+1) = starts E S k ∨ (starts E S (k+1)).card + k + 1 ≤ S.card := by
  have strict (j : ℕ) (h : starts E S (j+1) ≠ starts E S j) :=
    card_lt_card (ssubset_of_subset_of_ne (starts_sub E S j) h)
  induction k with
  | zero =>
    by_cases he : starts E S 1 = starts E S 0
    · exact .inl he
    exact .inr (strict 0 he)
  | succ k ih =>
    rcases ih with h|le
    · exact .inl (congrArg (fun T : Finset V => S.filter (fun u => ∃ v ∈ T, E u v)) h)
    by_cases he : starts E S (k+1+1) = starts E S (k+1)
    · exact .inl he
    have := strict (k+1) he
    right
    omega

theorem clamp_walks {n : ℕ} (hs : S.card ≤ n) (L : ℕ) :
    starts E S (min L (n-1)+1) = starts E S (L+1) := by
  by_cases h : L ≤ n-1
  · rw [min_eq_left h]
  rw [min_eq_right (by omega : n-1 ≤ L)]
  have fixed (k : ℕ) (hk : n ≤ k) : starts E S (k+1) = starts E S k :=
    (starts_drop E S k).resolve_right (by omega)
  have le : n-1 ≤ L := by omega
  clear h
  induction L, le using Nat.le_induction with
  | base => rfl
  | succ L l ih => exact ih.trans (fixed _ (by omega)).symm

variable [Fintype V] (N : Network V I) (w : V → V → ℤ)

def cap (V : Type) [Fintype V] (L : ℕ) := min L (Fintype.card V - 1)

lemma clamp_admits (L : ℕ) : N.Admits w (cap V L) S ↔ N.Admits w L S := by
  rw [Network.admits_iff,Network.admits_iff,Clean,Clean,cap,clamp_walks _ _ (card_le_univ S)]

theorem clamped_failure (L m : ℕ) :
    N.recognize w (cap V L) m S = none ↔ ¬ ∃ U, Fits (N.Admits w L) S m U := by
  rw [Network.failure,show N.Admits w (cap V L) = N.Admits w L from
    funext fun U => propext (clamp_admits U N w L)]

theorem clamped_nodes (L m : ℕ) :
    nodes (obstruction (N.high w) (N.low w) (cap V L)) m S ≤ (m+1)*(L+2)^m := by
  apply (search_size ..).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (min_le_left ..) _) _)

end ATSPCore
