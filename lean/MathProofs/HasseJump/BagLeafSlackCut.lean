import MathProofs.HasseJump.BagLeafSlack

/-! # Charging a bag across a guarded cut

The common names consume capacity before either private part.
When the first private part exceeds the allowance, the second fits
in the unused names of the guard. The first can take the slack
while leaving room for the second.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Slack
open Finset Select

variable {n a K : ℕ} {G : Fin n → Fin n → Bool} {W D S E T : Area n}

def amount (W D S : Area n) := ((W ∩ D) \ S).card

def bound (a K : ℕ) (W D S : Area n) := reserve a (K-W.card) (amount W D S)

theorem split_capacity (fit : W.card ≤ K) (sub : S ⊆ D) :
    K-(W ∩ S).card = amount W D S + (W \ D).card + (K-W.card) := by
  have h := card_sdiff_add_card_inter (W ∩ D) S
  rw [inter_assoc,inter_eq_right.mpr sub] at h
  have := card_sdiff_add_card_inter W D
  unfold amount
  omega

theorem heavy_outside (linked : OpenLinked G W) (cut : Guards G D S)
    (sub : S ⊆ D) (small : S.card ≤ a) (large : a < amount W D S) :
    (W \ D).card + (W ∩ S).card ≤ a := by
  have low := (card_le_card (show S \ W ⊆ S from sdiff_subset)).trans small
  have out := (linked D S cut).resolve_left (not_le.mpr (low.trans_lt large))
  have eq : (W \ D) \ S = W \ D :=
    Subset.antisymm sdiff_subset (fun _ m =>
      mem_sdiff.mpr ⟨m,fun h => (mem_sdiff.mp m).2 (sub h)⟩)
  rw [eq] at out
  have cover := card_sdiff_add_card_inter S W
  rw [inter_comm S W] at cover
  omega

theorem bound_mem (linked : OpenLinked G W) (fit : W.card ≤ K)
    (cut : Guards G D S) (sub : S ⊆ D) (small : S.card ≤ a) :
    bound a K W D S ∈ loads a (K-(W ∩ S).card) := by
  unfold bound
  apply reserve_mem (split_capacity fit sub)
  intro large
  exact (Nat.le_add_right _ _).trans (heavy_outside linked cut sub small large)

theorem bound_fits (a : ℕ) (fit : W.card ≤ K) (sub : S ⊆ D) :
    (W ∩ S).card + bound a K W D S + (W \ D).card ≤ K := by
  have cap := split_capacity fit sub
  have mask := (card_le_card (show W ∩ S ⊆ W from inter_subset_left)).trans fit
  have h := reserve_pair a (K-W.card) (amount W D S) (W \ D).card
  unfold bound
  omega

theorem other_le (W : Area n) (sep : D ∩ E ⊆ T) :
    amount W E T ≤ (W \ D).card := by
  unfold amount
  apply card_le_card
  intro x hx
  obtain ⟨m,off⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨(mem_inter.mp m).1,fun h =>
    off (sep (mem_inter.mpr ⟨h,(mem_inter.mp m).2⟩))⟩

theorem bound_pair (a : ℕ) (fit : W.card ≤ K) (sub : S ⊆ D) (sep : D ∩ E ⊆ T) :
    (W ∩ S).card + bound a K W D S + amount W E T ≤ K :=
  (Nat.add_le_add_left (other_le W sep) _).trans (bound_fits a fit sub)

theorem other_small (linked : OpenLinked G W) (cut : Guards G D S) (sub : S ⊆ D)
    (small : S.card ≤ a) (sep : D ∩ E ⊆ T) (large : a < amount W D S) :
    amount W E T ≤ a :=
  (other_le W sep).trans ((Nat.le_add_right _ _).trans
    (heavy_outside linked cut sub small large))

end HasseJump.Frontier.Detour.Leaf.Port.Slack
