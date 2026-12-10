import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# The gap model

Fix a chain `A` and `Q = {b₁ < b₂, c₁ < c₂}` (indices `0 = b₁`, `1 = b₂`, `2 = c₁`, `3 = c₂`).
A linear extension of the poset is encoded by `(κ, K, g)`:

* `κ` = number of `c`'s before `b₁`, `K` = number of `c`'s before `b₂` (`κ ≤ K ≤ 2`); these
  two numbers determine which of the six interleavings of `b₁b₂` and `c₁c₂` occurs;
* `g q` = number of chain elements before `q` (the *gap* of `q`).

Given the profile `(l, u)` (`l q` = number of chain elements below `q`, `u q` = number of chain
elements not above `q`), the extensions correspond exactly to the elements of `X l u`
(proved in `TwoPairs.Bridge`).  The events used are

* `b₁ ≺ c₁ ↔ κ = 0`, `b₁ ≺ c₂ ↔ κ ≤ 1`, `b₂ ≺ c₁ ↔ K = 0`, `b₂ ≺ c₂ ↔ K ≤ 1`;
* `q ≺ a_j ↔ g q ≤ j` (chain elements `a_0 < a_1 < ⋯` indexed from `0`).
-/

namespace TwoPairs

/-- A gap-model extension `(κ, K, g)`. -/
abbrev Ext := ℕ × ℕ × (Fin 4 → ℕ)

/-- `(κ, K)` is one of the six interleavings and `g` is weakly increasing along it. -/
def Valid (κ K : ℕ) (g : Fin 4 → ℕ) : Prop :=
  κ ≤ K ∧ K ≤ 2 ∧ g 0 ≤ g 1 ∧ g 2 ≤ g 3 ∧
  (1 ≤ κ → g 2 ≤ g 0) ∧ (2 ≤ κ → g 3 ≤ g 0) ∧ (κ = 0 → g 0 ≤ g 2) ∧ (κ ≤ 1 → g 0 ≤ g 3) ∧
  (1 ≤ K → g 2 ≤ g 1) ∧ (2 ≤ K → g 3 ≤ g 1) ∧ (K = 0 → g 1 ≤ g 2) ∧ (K ≤ 1 → g 1 ≤ g 3)

instance (κ K : ℕ) (g : Fin 4 → ℕ) : Decidable (Valid κ K g) := by
  unfold Valid; infer_instance

/-- The gap model of the profile `(l, u)` (Definition 2.3 of the paper). -/
def X (l u : Fin 4 → ℕ) : Finset Ext :=
  (Finset.range 3 ×ˢ Finset.range 3 ×ˢ Fintype.piFinset (fun i => Finset.Icc (l i) (u i))).filter
    (fun x => Valid x.1 x.2.1 x.2.2)

/-- Number of extensions. -/
def ext (l u : Fin 4 → ℕ) : ℕ := (X l u).card

/-- Number of extensions satisfying `p`. -/
def num (l u : Fin 4 → ℕ) (p : Ext → Prop) [DecidablePred p] : ℕ := ((X l u).filter p).card

/-- `n / e ∈ [1/3, 2/3]`, in integers. -/
def Bal (e n : ℕ) : Prop := e ≤ 3 * n ∧ 3 * n ≤ 2 * e

/-- The profile has a balanced pair (Definition 2.3): one of the four cross pairs `{bᵢ, cⱼ}`,
or a chain pair `{q, a_j}` with `a_j` incomparable to `q` (`l q ≤ j < u q`). -/
def HasBal (l u : Fin 4 → ℕ) : Prop :=
  Bal (ext l u) (num l u fun x => x.1 = 0) ∨ Bal (ext l u) (num l u fun x => x.1 ≤ 1) ∨
  Bal (ext l u) (num l u fun x => x.2.1 = 0) ∨ Bal (ext l u) (num l u fun x => x.2.1 ≤ 1) ∨
  ∃ q j, l q ≤ j ∧ j < u q ∧ Bal (ext l u) (num l u fun x => x.2.2 q ≤ j)

/-- Admissible profiles (Definition 2.3): the constraints satisfied by the profile of every poset
of Theorem 1.1 (Lemma 2.1). -/
def ProfileOK (l u : Fin 4 → ℕ) : Prop :=
  (∀ i, l i ≤ u i) ∧ l 0 ≤ l 1 ∧ u 0 ≤ u 1 ∧ l 2 ≤ l 3 ∧ u 2 ≤ u 3 ∧ l 3 ≤ u 0 ∧ l 1 ≤ u 2

/-- How many of two gaps `a ≤ b` (those of `c₁`, `c₂`) lie strictly before gap `j`. -/
def below2 (a b j : ℕ) : ℕ := (if a < j then 1 else 0) + (if b < j then 1 else 0)

theorem below2_cases (a b j : ℕ) (h : a ≤ b) :
    (below2 a b j = 0 ∧ j ≤ a) ∨ (below2 a b j = 1 ∧ a < j ∧ j ≤ b) ∨
      (below2 a b j = 2 ∧ b < j) := by
  unfold below2; split <;> split <;> omega

theorem forall_fin4 {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i; fin_cases i <;> assumption

theorem mem_X {l u : Fin 4 → ℕ} {x : Ext} :
    x ∈ X l u ↔ (∀ i, l i ≤ x.2.2 i ∧ x.2.2 i ≤ u i) ∧ Valid x.1 x.2.1 x.2.2 := by
  obtain ⟨κ, K, g⟩ := x
  simp only [X, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, -, h⟩, hv⟩; exact ⟨h, hv⟩
  · rintro ⟨h, hv⟩; exact ⟨⟨by unfold Valid at hv; omega, by unfold Valid at hv; omega, h⟩, hv⟩

/-- Membership in `X`, fully unfolded for `omega`. -/
theorem mem_X' {l u : Fin 4 → ℕ} {κ K : ℕ} {g : Fin 4 → ℕ} :
    (κ, K, g) ∈ X l u ↔
      (l 0 ≤ g 0 ∧ g 0 ≤ u 0) ∧ (l 1 ≤ g 1 ∧ g 1 ≤ u 1) ∧ (l 2 ≤ g 2 ∧ g 2 ≤ u 2) ∧
      (l 3 ≤ g 3 ∧ g 3 ≤ u 3) ∧ Valid κ K g := by
  rw [mem_X, forall_fin4]; simp only [and_assoc]

@[simp] theorem v4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
@[simp] theorem v4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
@[simp] theorem v4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
@[simp] theorem v4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

theorem fin4_funext {f g : Fin 4 → ℕ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) : f = g := by
  funext i; fin_cases i <;> assumption

/-- The six interleavings, each with its chain of gap inequalities. -/
theorem valid_iff (κ K : ℕ) (g : Fin 4 → ℕ) : Valid κ K g ↔
    (κ = 0 ∧ K = 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ g 2 ∧ g 2 ≤ g 3) ∨
    (κ = 0 ∧ K = 1 ∧ g 0 ≤ g 2 ∧ g 2 ≤ g 1 ∧ g 1 ≤ g 3) ∨
    (κ = 0 ∧ K = 2 ∧ g 0 ≤ g 2 ∧ g 2 ≤ g 3 ∧ g 3 ≤ g 1) ∨
    (κ = 1 ∧ K = 1 ∧ g 2 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ g 3) ∨
    (κ = 1 ∧ K = 2 ∧ g 2 ≤ g 0 ∧ g 0 ≤ g 3 ∧ g 3 ≤ g 1) ∨
    (κ = 2 ∧ K = 2 ∧ g 2 ≤ g 3 ∧ g 3 ≤ g 0 ∧ g 0 ≤ g 1) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    rcases (by omega : (κ = 0 ∧ K = 0) ∨ (κ = 0 ∧ K = 1) ∨ (κ = 0 ∧ K = 2) ∨ (κ = 1 ∧ K = 1) ∨
        (κ = 1 ∧ K = 2) ∨ (κ = 2 ∧ K = 2)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega, by omega, by omega⟩))))
  · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
      ⟨rfl, rfl, h⟩) <;> unfold Valid <;> omega

/-- The six interleavings (as a list, for `decide`). -/
def S6' : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

/-- A property of the interleaving `(κ, K)` of a valid extension, checked on the six cases. -/
theorem forall_valid {κ K : ℕ} {g : Fin 4 → ℕ} (P : ℕ → ℕ → Prop) (hv : Valid κ K g)
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h11 : P 1 1) (h12 : P 1 2) (h22 : P 2 2) :
    P κ K := by
  rcases (valid_iff κ K g).1 hv with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
    ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> assumption

theorem num_le_ext (l u : Fin 4 → ℕ) (p : Ext → Prop) [DecidablePred p] : num l u p ≤ ext l u :=
  Finset.card_filter_le _ _

/-- `num p + num ¬p = ext`. -/
theorem num_add_num_not (l u : Fin 4 → ℕ) (p : Ext → Prop) [DecidablePred p] :
    num l u p + num l u (fun x => ¬ p x) = ext l u :=
  Finset.card_filter_add_card_filter_not _

/-- Splitting a count along a second predicate. -/
theorem num_split (l u : Fin 4 → ℕ) (p q : Ext → Prop) [DecidablePred p] [DecidablePred q] :
    num l u (fun x => p x ∧ q x) + num l u (fun x => p x ∧ ¬ q x) = num l u p := by
  unfold num
  rw [← Finset.filter_filter, ← Finset.filter_filter]
  exact Finset.card_filter_add_card_filter_not _

theorem num_congr (l u : Fin 4 → ℕ) {p q : Ext → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ X l u, p x ↔ q x) : num l u p = num l u q := by
  unfold num; congr 1; exact Finset.filter_congr h

theorem num_mono (l u : Fin 4 → ℕ) {p q : Ext → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ X l u, p x → q x) : num l u p ≤ num l u q := by
  unfold num; exact Finset.card_le_card (Finset.monotone_filter_right _ fun x hx => h x hx)

theorem num_true (l u : Fin 4 → ℕ) : num l u (fun _ => True) = ext l u := by
  unfold num ext; rw [Finset.filter_true_of_mem fun _ _ => trivial]

theorem bal_compl {e n : ℕ} (h : n ≤ e) : Bal e (e - n) ↔ Bal e n := by
  unfold Bal; omega

/-- Balancedness of `p` is that of its complement. -/
theorem bal_num_not (l u : Fin 4 → ℕ) (p : Ext → Prop) [DecidablePred p] :
    Bal (ext l u) (num l u fun x => ¬ p x) ↔ Bal (ext l u) (num l u p) := by
  have h := num_add_num_not l u p
  unfold Bal; omega

end TwoPairs
