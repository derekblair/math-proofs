import MathProofs.PosetSharedMiddle.Chain
import MathProofs.PosetSharedMiddle.Binomial

/-!
# The shared middle-anchor budget

PR #318, `README.md`: in a finite poset of range at most `D`, every feasible three-mark
order `a ≺ b ≺ c` has probability at least `1/F(D)`.

Impose `a ≺ b`, then `b ≺ c`. By `chain_count`, the two steps cost
`C(o₀ + n₁, n₁) · C(o₁ + n₂, n₂)`. The end charges satisfy `o₀ ≤ π(a) ≤ D` and
`n₂ ≤ π(c) ≤ D`, so the cost is at most `f_D(n₁) f_D(o₁)`. The two charges on the middle
anchor share its budget, `n₁ + o₁ ≤ π(b) ≤ D`, and `f_mul_le_F` bounds the product by
`F(D)`.
-/

namespace PosetSharedMiddle

universe u

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- Counting form of the shared middle-anchor budget. -/
theorem shared_middle_count {D : ℕ} (hD : IsThin α D) {a b c : α}
    (hfeas : ∃ L : LinExt α, L.Before a b ∧ L.Before b c) :
    Nat.card (LinExt α) ≤ Nat.card {L : LinExt α // L.Before a b ∧ L.Before b c} * F D := by
  have hchain : ∀ L : LinExt α, [a, b, c].IsChain L.Before ↔ L.Before a b ∧ L.Before b c := by
    intro L
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  obtain ⟨n, o, hcon, hcount⟩ := chain_count 3 [a, b, c] rfl (by
    obtain ⟨L, hL⟩ := hfeas
    exact ⟨L, (hchain L).mpr hL⟩)
  have ha : n 0 + o 0 ≤ incompDeg a := hcon 0 (by simp)
  have hb : n 1 + o 1 ≤ incompDeg b := hcon 1 (by simp)
  have hc : n 2 + o 2 ≤ incompDeg c := hcon 2 (by simp)
  have hDa := hD a
  have hDb := hD b
  have hDc := hD c
  have hprod : ∏ i ∈ Finset.range (3 - 1), (o i + n (i + 1)).choose (n (i + 1)) ≤ F D := by
    simp only [show 3 - 1 = 2 from rfl, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    have h₁ : (o 0 + n 1).choose (n 1) ≤ f D (n 1) := Nat.choose_le_choose _ (by omega)
    have h₂ : (o 1 + n 2).choose (n 2) ≤ f D (o 1) := by
      rw [← Nat.choose_symm_add]
      exact Nat.choose_le_choose _ (by omega)
    calc (o 0 + n (0 + 1)).choose (n (0 + 1)) * (o 1 + n (1 + 1)).choose (n (1 + 1))
        ≤ f D (n 1) * f D (o 1) := Nat.mul_le_mul h₁ h₂
      _ ≤ F D := f_mul_le_F (by omega)
  have hcard : Nat.card {L : LinExt α // [a, b, c].IsChain L.Before} =
      Nat.card {L : LinExt α // L.Before a b ∧ L.Before b c} :=
    Nat.card_congr (Equiv.subtypeEquivRight hchain)
  rw [hcard] at hcount
  exact hcount.trans (Nat.mul_le_mul_left _ hprod)

/-- **Shared middle-anchor budget** (PR #318): `P[a ≺ b ≺ c] ≥ 1/F(D)` for every feasible
three-mark order in a finite poset of range at most `D`. -/
theorem shared_middle {D : ℕ} (hD : IsThin α D) {a b c : α}
    (hfeas : ∃ L : LinExt α, L.Before a b ∧ L.Before b c) :
    1 / (F D : ℝ) ≤ prob fun L : LinExt α => L.Before a b ∧ L.Before b c :=
  one_div_le_prob (shared_middle_count hD hfeas)

theorem sharedMiddleBound : SharedMiddleBound :=
  fun _ _ _ _ hD _ _ _ hfeas => shared_middle hD hfeas

end PosetSharedMiddle
