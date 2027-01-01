import MathProofs.DyadicRank.Bicliques
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic

/-! Forget the orders on both shores. Every choice is a pair x<y and
a p-subset of their common neighbors, with extra host edges allowed. -/
noncomputable section
namespace DyadicRank
open Finset
open scoped Classical

private theorem inj_count {V : Type} [Fintype V] [DecidableEq V] (p : ℕ) (s : Finset V) :
    (∑ f : Fin p → V, if Function.Injective f ∧ (∀ i, f i ∈ s) then (1 : ℚ) else 0) =
      (p.factorial : ℚ) * s.card.choose p := by
  let F := univ.filter fun f : Fin p → V => Function.Injective f ∧ ∀ i, f i ∈ s
  have he : (univ : Finset (Fin p ↪ s)).card = F.card := by
    refine card_bij (fun g _ i => (g i).val) ?_ ?_ ?_
    · intro g _
      exact mem_filter.mpr ⟨mem_univ _, Subtype.val_injective.comp g.injective,
        fun i => (g i).property⟩
    · intro g _ g' _ he
      ext i
      exact congrFun he i
    · intro f hf
      obtain ⟨_, hi, hs⟩ := mem_filter.mp hf
      let g : Fin p ↪ s := ⟨fun i => ⟨f i, hs i⟩, fun _ _ h => hi (congrArg Subtype.val h)⟩
      exact ⟨g, mem_univ _, rfl⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change (F.card : ℚ) = _
  rw [← he, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

variable {V : Type} [Fintype V] [LinearOrder V]

def copies (N : V → Finset V) (p : ℕ) : ℕ :=
  ∑ x, ∑ y, if x < y then (powersetCard p (N x ∩ N y)).card else 0

/-- The shore with two vertices is distinguished. For p at least three
the shore sizes already distinguish the two parts of the edge copy. -/
theorem biclique_copies (o : Order V) (N : V → Finset V) (hN : ∀ x, x ∉ N x)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (p : ℕ) :
    biclique o N (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1) =
      2 * (p.factorial : ℚ) * copies N p := by
  let B := fun x y => if x < y then ((N x ∩ N y).card.choose p : ℚ) else 0
  have hB : (copies N p : ℚ) = ∑ x, ∑ y, B x y := by
    simp [copies, B, card_powersetCard, apply_ite Nat.cast]
  have hswap : (∑ x, ∑ y, B y x) = (∑ x, ∑ y, B x y) := sum_comm
  rw [biclique_literal o N hN, hB, show 2 * (p.factorial : ℚ) *
      (∑ x, ∑ y, B x y) = (p.factorial : ℚ) *
        ((∑ x, ∑ y, B x y) + ∑ x, ∑ y, B y x) by rw [hswap]; ring]
  simp only [← sum_add_distrib, mul_sum, prod_const_one, one_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have he : ∀ a, (a ≠ x ∧ a ≠ y ∧ a ∈ N x ∧ y ∈ N a) ↔ a ∈ N x ∩ N y := by
    intro a
    rw [mem_inter]
    exact ⟨fun h => ⟨h.2.2.1, (hs _ _).mpr h.2.2.2⟩, fun h =>
      ⟨fun hx => hN x (hx ▸ h.1), fun hy => hN y (hy ▸ h.2), h.1, (hs _ _).mp h.2⟩⟩
  simp_rw [he, inj_count]
  rcases lt_trichotomy x y with h | h | h
  · simp [B, h, h.ne, not_lt_of_ge h.le]
  · subst y
    simp [B]
  · simp [B, h, h.ne', not_lt_of_ge h.le, inter_comm (N y) (N x)]

end DyadicRank
