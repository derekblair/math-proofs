import MathProofs.HasseJump.ExpressionProbeBack
import MathProofs.HasseJump.ExpressionProbeLeast
import MathProofs.HasseJump.ExpressionProbeSeed

/-! # Bounded augmentation from a fixed basis to a certified minimum cut

Each search either enlarges the independent family or finds a closed
layer. These bounds count layers and augmentations. The noncomputable
definitions still use mathematical span tests and arbitrary choices
from finite sets of witnesses.
-/

namespace HasseJump.Clique.Search.Probe
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] (G : V → V → Prop) [DecidableRel G]

noncomputable def seek (W U : Finset V) (B : Finset (V × Bool)) :
    ℕ → ℕ → Finset V ⊕ Finset (V × Bool)
  | _, 0 => .inl W
  | j, fuel+1 =>
    let S := layer G W U B j
    if hit : ∃ p ∈ owners S, ¬ Spanned G B p then
      .inr (insert hit.choose (back G W U B j hit.choose.1))
    else if layer G W U B (j+1) = S then .inl (W ∪ S)
    else seek W U B (j+1) fuel

variable [Fintype V]

def Progress (T W : Finset V) (B : Finset (V × Bool)) :
    Finset V ⊕ Finset (V × Bool) → Prop
  | .inl S => Leftmost G T W S
  | .inr C => Matching G W (univ \ (T \ W)) C ∧ C.card = B.card + 1

noncomputable def rounds (T W : Finset V) : ℕ → Finset (V × Bool) → Finset V
  | 0, _ => W
  | fuel+1, B =>
    match seek G W (univ \ (T \ W)) B 0 (Fintype.card V+1) with
    | .inl S => S
    | .inr C => rounds T W fuel C

noncomputable def solve (T W : Finset V) :=
  rounds G T W (Fintype.card V+1) (initial G W)

variable {G} {T W : Finset V} {B : Finset (V × Bool)} {j fuel : ℕ}

theorem seek_spec (sub : W ⊆ T) (h : Matching G W (univ \ (T \ W)) B)
    (safe : ∀ i < j, Blocked G (layer G W (univ \ (T \ W)) B i) B)
    (time : Fintype.card V < fuel + (layer G W (univ \ (T \ W)) B j).card) :
    Progress G T W B (seek G W (univ \ (T \ W)) B j fuel) := by
  let U := univ \ (T \ W)
  induction fuel generalizing j with
  | zero =>
    rw [zero_add] at time
    exact (time.not_ge (card_le_univ _)).elim
  | succ fuel ih =>
    simp only [seek]
    split
    · rename_i hit
      exact augment h hit.choose_spec.1 hit.choose_spec.2 safe
    · rename_i none
      have done : Blocked G (layer G W U B j) B := by
        intro p hp
        by_contra bad
        exact none ⟨p,hp,bad⟩
      split
      · rename_i stop
        exact h.least sub stop done
      · rename_i grows
        have lt : (layer G W U B j).card < (layer G W U B (j+1)).card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨layer_mono,Ne.symm grows⟩)
        refine ih ?_ ?_
        · intro i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with old | rfl
          · exact safe i old
          · exact done
        · change Fintype.card V < fuel + (layer G W U B (j+1)).card
          change Fintype.card V < fuel+1 + (layer G W U B j).card at time
          omega

theorem rounds_spec (sub : W ⊆ T) (h : Matching G W (univ \ (T \ W)) B)
    (time : Fintype.card V < fuel + B.card) :
    Leftmost G T W (rounds G T W fuel B) := by
  induction fuel generalizing B with
  | zero =>
    have := h.bound
    omega
  | succ fuel ih =>
    have step := seek_spec sub h (j := 0) (fuel := Fintype.card V+1)
      (fun _ m => (Nat.not_lt_zero _ m).elim) (by omega)
    rw [rounds]
    cases e : seek G W (univ \ (T \ W)) B 0 (Fintype.card V+1) with
    | inl S =>
      rw [e] at step
      exact step
    | inr C =>
      rw [e,Progress] at step
      obtain ⟨next,size⟩ := step
      exact ih next (by omega)

theorem solve_least (sub : W ⊆ T) : Leftmost G T W (solve G T W) := by
  have avail : W ⊆ univ \ (T \ W) := fun _ m =>
    mem_sdiff.mpr ⟨mem_univ _,fun b => (mem_sdiff.mp b).2 m⟩
  exact rounds_spec sub (initial_valid G avail) (by omega)

theorem solve_spec (sub : W ⊆ T) : RankCertificate G T W (solve G T W) :=
  (solve_least sub).1

theorem solve_oracle (sym : ∀ x y, G x y → G y x) :
    ∃ ask : Oracle V, Separates G ask ∧ ∀ T W,
      (ask T W).side = solve G T W ∧ (ask T W).price = cutRank G (solve G T W) :=
  certified_oracle sym (solve G) fun _ _ sub => solve_spec sub

end HasseJump.Clique.Search.Probe
