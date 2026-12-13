import MathProofs.FranklHeightSix.Published.VaughanCert
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Vaughan's three-sets theorem

Proves `VaughanThree` (Vaughan 2004, *Three-sets in a union-closed family*, JCMCC 49):
any union-closed family containing three distinct 3-element sets with a common element
has an element (in fact, inside the union of the three 3-sets) belonging to at least half
of its members.

The proof classifies the three 2-element residual edges `A \ {a}`, `B \ {a}`, `C \ {a}`
into the five isomorphism types (`K₃`, `K₁,₃`, `P₄`, `P₃ + K₂`, `3K₂`) and dispatches each
to its kernel-verified Poonen certificate in `VaughanCert`.
-/

namespace FranklHeightSix

namespace Vaughan

open Finset Poonen VaughanCert

/-! ### 1. Bitmask weight evaluation on `encFin` -/

theorem div_two_pow_mod_two_encFin {m : ℕ} (s : Finset (Fin m)) (i : Fin m) :
    (encFin s / 2 ^ i.val) % 2 = if i ∈ s then 1 else 0 := by
  have h1 := testBit_encFin s i.val
  rw [Nat.testBit_eq_decide_div_mod_eq] at h1
  simp only [i.isLt, ↓reduceDIte] at h1
  by_cases hi : i ∈ s
  · simp only [hi, ↓reduceIte, decide_true, decide_eq_true_eq] at h1 ⊢
    exact h1
  · simp only [hi, ↓reduceIte, decide_false, decide_eq_false_iff_not] at h1 ⊢
    omega

theorem bit_mul_encFin {m : ℕ} (s : Finset (Fin m)) (i : Fin m) (c : ℕ) :
    ((encFin s / 2 ^ i.val) % 2) * c = if i ∈ s then c else 0 := by
  rw [div_two_pow_mod_two_encFin]
  split_ifs <;> simp

theorem sum_fin_eq_wt4 (w0 w1 w2 w3 : ℕ) (s : Finset (Fin 4)) :
    wt4 w0 w1 w2 w3 (encFin s) = ∑ i ∈ s, (![w0, w1, w2, w3] : Fin 4 → ℕ) i := by
  have hsum : ∑ i ∈ s, (![w0, w1, w2, w3] : Fin 4 → ℕ) i =
      ∑ i : Fin 4, if i ∈ s then (![w0, w1, w2, w3] : Fin 4 → ℕ) i else 0 := by
    rw [← sum_filter]; congr 1; ext i; simp
  rw [hsum, Fin.sum_univ_four]
  unfold wt4
  have h0 := bit_mul_encFin s (0 : Fin 4) w0
  have h1 := bit_mul_encFin s (1 : Fin 4) w1
  have h2 := bit_mul_encFin s (2 : Fin 4) w2
  have h3 := bit_mul_encFin s (3 : Fin 4) w3
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_one, pow_one,
    Fin.val_two, Nat.reducePow] at h0 h1 h2 h3
  have h3' : ((encFin s / 8) % 2) * w3 = if (3 : Fin 4) ∈ s then w3 else 0 := by
    simpa using h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

theorem sum_fin_eq_wt5 (w0 w1 w2 w3 w4 : ℕ) (s : Finset (Fin 5)) :
    wt5 w0 w1 w2 w3 w4 (encFin s) = ∑ i ∈ s, (![w0, w1, w2, w3, w4] : Fin 5 → ℕ) i := by
  have hsum : ∑ i ∈ s, (![w0, w1, w2, w3, w4] : Fin 5 → ℕ) i =
      ∑ i : Fin 5, if i ∈ s then (![w0, w1, w2, w3, w4] : Fin 5 → ℕ) i else 0 := by
    rw [← sum_filter]; congr 1; ext i; simp
  rw [hsum, Fin.sum_univ_five]
  unfold wt5 wt4
  have h0 := bit_mul_encFin s (0 : Fin 5) w0
  have h1 := bit_mul_encFin s (1 : Fin 5) w1
  have h2 := bit_mul_encFin s (2 : Fin 5) w2
  have h3 := bit_mul_encFin s (3 : Fin 5) w3
  have h4 := bit_mul_encFin s (4 : Fin 5) w4
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_one, pow_one,
    Fin.val_two, Nat.reducePow] at h0 h1 h2 h3 h4
  have h3' : ((encFin s / 8) % 2) * w3 = if (3 : Fin 5) ∈ s then w3 else 0 := by simpa using h3
  have h4' : ((encFin s / 16) % 2) * w4 = if (4 : Fin 5) ∈ s then w4 else 0 := by simpa using h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

theorem sum_fin_eq_wt6 (w0 w1 w2 w3 w4 w5 : ℕ) (s : Finset (Fin 6)) :
    wt6 w0 w1 w2 w3 w4 w5 (encFin s) = ∑ i ∈ s, (![w0, w1, w2, w3, w4, w5] : Fin 6 → ℕ) i := by
  have hsum : ∑ i ∈ s, (![w0, w1, w2, w3, w4, w5] : Fin 6 → ℕ) i =
      ∑ i : Fin 6, if i ∈ s then (![w0, w1, w2, w3, w4, w5] : Fin 6 → ℕ) i else 0 := by
    rw [← sum_filter]; congr 1; ext i; simp
  rw [hsum, Fin.sum_univ_six]
  unfold wt6 wt5 wt4
  have h0 := bit_mul_encFin s (0 : Fin 6) w0
  have h1 := bit_mul_encFin s (1 : Fin 6) w1
  have h2 := bit_mul_encFin s (2 : Fin 6) w2
  have h3 := bit_mul_encFin s (3 : Fin 6) w3
  have h4 := bit_mul_encFin s (4 : Fin 6) w4
  have h5 := bit_mul_encFin s (5 : Fin 6) w5
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_one, pow_one,
    Fin.val_two, Nat.reducePow] at h0 h1 h2 h3 h4 h5
  have h3' : ((encFin s / 8) % 2) * w3 = if (3 : Fin 6) ∈ s then w3 else 0 := by simpa using h3
  have h4' : ((encFin s / 16) % 2) * w4 = if (4 : Fin 6) ∈ s then w4 else 0 := by simpa using h4
  have h5' : ((encFin s / 32) % 2) * w5 = if (5 : Fin 6) ∈ s then w5 else 0 := by simpa using h5
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

theorem sum_fin_eq_wt7 (w0 w1 w2 w3 w4 w5 w6 : ℕ) (s : Finset (Fin 7)) :
    wt7 w0 w1 w2 w3 w4 w5 w6 (encFin s) =
      ∑ i ∈ s, (![w0, w1, w2, w3, w4, w5, w6] : Fin 7 → ℕ) i := by
  have hsum : ∑ i ∈ s, (![w0, w1, w2, w3, w4, w5, w6] : Fin 7 → ℕ) i =
      ∑ i : Fin 7, if i ∈ s then (![w0, w1, w2, w3, w4, w5, w6] : Fin 7 → ℕ) i else 0 := by
    rw [← sum_filter]; congr 1; ext i; simp
  rw [hsum, Fin.sum_univ_seven]
  unfold wt7 wt6 wt5 wt4
  have h0 := bit_mul_encFin s (0 : Fin 7) w0
  have h1 := bit_mul_encFin s (1 : Fin 7) w1
  have h2 := bit_mul_encFin s (2 : Fin 7) w2
  have h3 := bit_mul_encFin s (3 : Fin 7) w3
  have h4 := bit_mul_encFin s (4 : Fin 7) w4
  have h5 := bit_mul_encFin s (5 : Fin 7) w5
  have h6 := bit_mul_encFin s (6 : Fin 7) w6
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_one, pow_one,
    Fin.val_two, Nat.reducePow] at h0 h1 h2 h3 h4 h5 h6
  have h3' : ((encFin s / 8) % 2) * w3 = if (3 : Fin 7) ∈ s then w3 else 0 := by simpa using h3
  have h4' : ((encFin s / 16) % 2) * w4 = if (4 : Fin 7) ∈ s then w4 else 0 := by simpa using h4
  have h5' : ((encFin s / 32) % 2) * w5 = if (5 : Fin 7) ∈ s then w5 else 0 := by simpa using h5
  have h6' : ((encFin s / 64) % 2) * w6 = if (6 : Fin 7) ∈ s then w6 else 0 := by simpa using h6
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

theorem pullFin_triple {α : Type*} [DecidableEq α] {m : ℕ} {e : Fin m → α}
    (he : Function.Injective e) (i j k : Fin m) :
    pullFin e ({e i, e j, e k} : Finset α) = {i, j, k} := by
  ext t; simp [pullFin, he.eq_iff]

theorem triple_subset_image {α : Type*} [DecidableEq α] {m : ℕ} (e : Fin m → α) (i j k : Fin m) :
    ({e i, e j, e k} : Finset α) ⊆ univ.image e := by
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> exact mem_image_of_mem e (mem_univ _)

/-! ### 2. Five canonical FC-family lemmas -/

section FiveTypes

variable {α : Type*} [DecidableEq α]

theorem majority_k3 {G : Finset (Finset α)} (hcl : UnionClosed G)
    {e : Fin 4 → α} (he : Function.Injective e)
    (h1 : ({e 0, e 1, e 2} : Finset α) ∈ G)
    (h2 : ({e 0, e 1, e 3} : Finset α) ∈ G)
    (h3 : ({e 0, e 2, e 3} : Finset α) ∈ G) :
    ∃ x ∈ univ.image e, G.card ≤ 2 * freq G x := by
  let w : Fin 4 → ℕ := ![1, 1, 1, 1]
  refine exists_majority_of_codes_nonneg (𝒜 := {{e 0, e 1, e 2}, {e 0, e 1, e 3}, {e 0, e 2, e 3}})
    (A := [7, 11, 13]) (w := w) (sh := fun x => 2 * ((wt_k3 x : ℤ) - 2)) he hcl
    (by
      intro X hX; simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption)
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · refine ⟨{e 0, e 1, e 2}, by simp, triple_subset_image e 0 1 2, ?_⟩
        rw [pullFin_triple he]; decide
      · refine ⟨{e 0, e 1, e 3}, by simp, triple_subset_image e 0 1 3, ?_⟩
        rw [pullFin_triple he]; decide
      · refine ⟨{e 0, e 2, e 3}, by simp, triple_subset_image e 0 2 3, ?_⟩
        rw [pullFin_triple he]; decide)
    (by decide)
    (fun s => by
      have hw : wt_k3 (encFin s) = ∑ i ∈ s, w i := sum_fin_eq_wt4 1 1 1 1 s
      have hW : ∑ i : Fin 4, (w i : ℤ) = 4 := by decide
      rw [hw, hW]; push_cast; ring)
    (fun codes hlt hne huc hA => by
      have h := k3_codes_nonneg hlt hne huc
        (fun x hx => hA x hx 7 (by simp))
        (fun x hx => hA x hx 11 (by simp))
        (fun x hx => hA x hx 13 (by simp))
      rw [← Finset.mul_sum]; omega)

theorem majority_k13 {G : Finset (Finset α)} (hcl : UnionClosed G)
    {e : Fin 5 → α} (he : Function.Injective e)
    (h1 : ({e 0, e 1, e 2} : Finset α) ∈ G)
    (h2 : ({e 0, e 1, e 3} : Finset α) ∈ G)
    (h3 : ({e 0, e 1, e 4} : Finset α) ∈ G) :
    ∃ x ∈ univ.image e, G.card ≤ 2 * freq G x := by
  let w : Fin 5 → ℕ := ![3, 3, 2, 2, 2]
  refine exists_majority_of_codes_nonneg (𝒜 := {{e 0, e 1, e 2}, {e 0, e 1, e 3}, {e 0, e 1, e 4}})
    (A := [7, 11, 19]) (w := w) (sh := fun x => 2 * ((wt_k13 x : ℤ) - 6)) he hcl
    (by
      intro X hX; simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption)
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · refine ⟨{e 0, e 1, e 2}, by simp, triple_subset_image e 0 1 2, ?_⟩
        rw [pullFin_triple he]; decide
      · refine ⟨{e 0, e 1, e 3}, by simp, triple_subset_image e 0 1 3, ?_⟩
        rw [pullFin_triple he]; decide
      · refine ⟨{e 0, e 1, e 4}, by simp, triple_subset_image e 0 1 4, ?_⟩
        rw [pullFin_triple he]; decide)
    (by decide)
    (fun s => by
      have hw : wt_k13 (encFin s) = ∑ i ∈ s, w i := sum_fin_eq_wt5 3 3 2 2 2 s
      have hW : ∑ i : Fin 5, (w i : ℤ) = 12 := by decide
      rw [hw, hW]; push_cast; ring)
    (fun codes hlt hne huc hA => by
      have h := k13_codes_nonneg hlt hne huc
        (fun x hx => hA x hx 7 (by simp))
        (fun x hx => hA x hx 11 (by simp))
        (fun x hx => hA x hx 19 (by simp))
      rw [← Finset.mul_sum]; omega)

theorem majority_p4 {G : Finset (Finset α)} (hcl : UnionClosed G)
    {e : Fin 5 → α} (he : Function.Injective e)
    (h1 : ({e 0, e 1, e 2} : Finset α) ∈ G)
    (h2 : ({e 0, e 2, e 3} : Finset α) ∈ G)
    (h3 : ({e 0, e 3, e 4} : Finset α) ∈ G) :
    ∃ x ∈ univ.image e, G.card ≤ 2 * freq G x := by
  let w : Fin 5 → ℕ := ![4, 2, 3, 3, 2]
  refine exists_majority_of_codes_nonneg (𝒜 := {{e 0, e 1, e 2}, {e 0, e 2, e 3}, {e 0, e 3, e 4}})
    (A := [7, 13, 25]) (w := w) (sh := fun x => 2 * ((wt_p4 x : ℤ) - 7)) he hcl
    (by
      intro X hX; simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption)
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · refine ⟨{e 0, e 1, e 2}, by simp, triple_subset_image e 0 1 2, ?_⟩
        rw [pullFin_triple he]; decide
      · refine ⟨{e 0, e 2, e 3}, by simp, triple_subset_image e 0 2 3, ?_⟩
        rw [pullFin_triple he]; decide
      · refine ⟨{e 0, e 3, e 4}, by simp, triple_subset_image e 0 3 4, ?_⟩
        rw [pullFin_triple he]; decide)
    (by decide)
    (fun s => by
      have hw : wt_p4 (encFin s) = ∑ i ∈ s, w i := sum_fin_eq_wt5 4 2 3 3 2 s
      have hW : ∑ i : Fin 5, (w i : ℤ) = 14 := by decide
      rw [hw, hW]; push_cast; ring)
    (fun codes hlt hne huc hA => by
      have h := p4_codes_nonneg hlt hne huc
        (fun x hx => hA x hx 7 (by simp))
        (fun x hx => hA x hx 13 (by simp))
        (fun x hx => hA x hx 25 (by simp))
      rw [← Finset.mul_sum]; omega)

theorem majority_p3k2 {G : Finset (Finset α)} (hcl : UnionClosed G)
    {e : Fin 6 → α} (he : Function.Injective e)
    (h1 : ({e 0, e 1, e 2} : Finset α) ∈ G)
    (h2 : ({e 0, e 2, e 3} : Finset α) ∈ G)
    (h3 : ({e 0, e 4, e 5} : Finset α) ∈ G) :
    ∃ x ∈ univ.image e, G.card ≤ 2 * freq G x := by
  let w : Fin 6 → ℕ := ![10, 5, 8, 5, 5, 5]
  refine exists_majority_of_codes_nonneg (𝒜 := {{e 0, e 1, e 2}, {e 0, e 2, e 3}, {e 0, e 4, e 5}})
    (A := [7, 13, 49]) (w := w) (sh := fun x => 2 * ((wt_p3k2 x : ℤ) - 19)) he hcl
    (by
      intro X hX; simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption)
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · refine ⟨{e 0, e 1, e 2}, by simp, triple_subset_image e 0 1 2, ?_⟩
        rw [pullFin_triple he]; decide
      · refine ⟨{e 0, e 2, e 3}, by simp, triple_subset_image e 0 2 3, ?_⟩
        rw [pullFin_triple he]; decide
      · refine ⟨{e 0, e 4, e 5}, by simp, triple_subset_image e 0 4 5, ?_⟩
        rw [pullFin_triple he]; decide)
    (by decide)
    (fun s => by
      have hw : wt_p3k2 (encFin s) = ∑ i ∈ s, w i := sum_fin_eq_wt6 10 5 8 5 5 5 s
      have hW : ∑ i : Fin 6, (w i : ℤ) = 38 := by decide
      rw [hw, hW]; push_cast; ring)
    (fun codes hlt hne huc hA => by
      have h := p3k2_codes_nonneg hlt hne huc
        (fun x hx => hA x hx 7 (by simp))
        (fun x hx => hA x hx 13 (by simp))
        (fun x hx => hA x hx 49 (by simp))
      rw [← Finset.mul_sum]; omega)

theorem majority_threeK2 {G : Finset (Finset α)} (hcl : UnionClosed G)
    {e : Fin 7 → α} (he : Function.Injective e)
    (h1 : ({e 0, e 1, e 2} : Finset α) ∈ G)
    (h2 : ({e 0, e 3, e 4} : Finset α) ∈ G)
    (h3 : ({e 0, e 5, e 6} : Finset α) ∈ G) :
    ∃ x ∈ univ.image e, G.card ≤ 2 * freq G x := by
  let w : Fin 7 → ℕ := ![2, 1, 1, 1, 1, 1, 1]
  refine exists_majority_of_codes_nonneg (𝒜 := {{e 0, e 1, e 2}, {e 0, e 3, e 4}, {e 0, e 5, e 6}})
    (A := [7, 25, 97]) (w := w) (sh := fun x => 2 * ((wt_3k2 x : ℤ) - 4)) he hcl
    (by
      intro X hX; simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption)
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · refine ⟨{e 0, e 1, e 2}, by simp, triple_subset_image e 0 1 2, ?_⟩
        rw [pullFin_triple he]; decide
      · refine ⟨{e 0, e 3, e 4}, by simp, triple_subset_image e 0 3 4, ?_⟩
        rw [pullFin_triple he]; decide
      · refine ⟨{e 0, e 5, e 6}, by simp, triple_subset_image e 0 5 6, ?_⟩
        rw [pullFin_triple he]; decide)
    (by decide)
    (fun s => by
      have hw : wt_3k2 (encFin s) = ∑ i ∈ s, w i := sum_fin_eq_wt7 2 1 1 1 1 1 1 s
      have hW : ∑ i : Fin 7, (w i : ℤ) = 8 := by decide
      rw [hw, hW]; push_cast; ring)
    (fun codes hlt hne huc hA => by
      have h := threeK2_codes_nonneg hlt hne huc
        (fun x hx => hA x hx 7 (by simp))
        (fun x hx => hA x hx 25 (by simp))
        (fun x hx => hA x hx 97 (by simp))
      rw [← Finset.mul_sum]; omega)

/-! ### 3. Classification of three distinct 3-sets with a common point -/

private theorem card_two_eq_pair {E : Finset α} (hE : E.card = 2) :
    ∃ u v, u ≠ v ∧ E = {u, v} := Finset.card_eq_two.1 hE

private theorem pair_inter_nonempty {E₁ E₂ : Finset α}
    (h1 : E₁.card = 2) (h2 : E₂.card = 2) (hne : E₁ ≠ E₂) (hint : (E₁ ∩ E₂).Nonempty) :
    ∃ x u v, x ≠ u ∧ x ≠ v ∧ u ≠ v ∧ E₁ = {x, u} ∧ E₂ = {x, v} := by
  obtain ⟨x, hx⟩ := hint
  obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
  have h1' : (E₁.erase x).card = 1 := by rw [card_erase_of_mem hx1, h1]
  have h2' : (E₂.erase x).card = 1 := by rw [card_erase_of_mem hx2, h2]
  obtain ⟨u, hu⟩ := card_eq_one.1 h1'
  obtain ⟨v, hv⟩ := card_eq_one.1 h2'
  have hxu : x ≠ u := by
    intro h; subst h
    have : x ∈ E₁.erase x := by rw [hu]; simp
    exact (mem_erase.1 this).1 rfl
  have hxv : x ≠ v := by
    intro h; subst h
    have : x ∈ E₂.erase x := by rw [hv]; simp
    exact (mem_erase.1 this).1 rfl
  have hE1 : E₁ = {x, u} := by rw [← insert_erase hx1, hu]
  have hE2 : E₂ = {x, v} := by rw [← insert_erase hx2, hv]
  have huv : u ≠ v := by
    intro h; subst h; exact hne (hE1.trans hE2.symm)
  exact ⟨x, u, v, hxu, hxv, huv, hE1, hE2⟩

private theorem majority_disj_all {G : Finset (Finset α)} (hcl : UnionClosed G)
    {a : α} {E₁ E₂ E₃ : Finset α}
    (hA : insert a E₁ ∈ G) (hB : insert a E₂ ∈ G) (hC : insert a E₃ ∈ G)
    (ha1 : a ∉ E₁) (ha2 : a ∉ E₂) (ha3 : a ∉ E₃)
    (hc1 : E₁.card = 2) (hc2 : E₂.card = 2) (hc3 : E₃.card = 2)
    (hd12 : Disjoint E₁ E₂) (hd13 : Disjoint E₁ E₃) (hd23 : Disjoint E₂ E₃) :
    ∃ x ∈ insert a (E₁ ∪ E₂ ∪ E₃), G.card ≤ 2 * freq G x := by
  obtain ⟨u₁, u₂, hu, rfl⟩ := card_two_eq_pair hc1
  obtain ⟨v₁, v₂, hv, rfl⟩ := card_two_eq_pair hc2
  obtain ⟨w₁, w₂, hw, rfl⟩ := card_two_eq_pair hc3
  let e : Fin 7 → α := ![a, u₁, u₂, v₁, v₂, w₁, w₂]
  have he : Function.Injective e := by
    intro i j hij
    simp only [mem_insert, mem_singleton, not_or] at ha1 ha2 ha3
    simp only [disjoint_left, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
      not_or] at hd12 hd13 hd23
    fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  obtain ⟨x, hx, hfreq⟩ := majority_threeK2 hcl he hA hB hC
  refine ⟨x, ?_, hfreq⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  fin_cases i <;> simp [e]

private theorem majority_one_inter {G : Finset (Finset α)} (hcl : UnionClosed G)
    {a : α} {E₁ E₂ E₃ : Finset α}
    (hA : insert a E₁ ∈ G) (hB : insert a E₂ ∈ G) (hC : insert a E₃ ∈ G)
    (ha1 : a ∉ E₁) (ha2 : a ∉ E₂) (ha3 : a ∉ E₃)
    (hc1 : E₁.card = 2) (hc2 : E₂.card = 2) (hc3 : E₃.card = 2)
    (hne12 : E₁ ≠ E₂) (hi12 : (E₁ ∩ E₂).Nonempty)
    (hd13 : Disjoint E₁ E₃) (hd23 : Disjoint E₂ E₃) :
    ∃ x ∈ insert a (E₁ ∪ E₂ ∪ E₃), G.card ≤ 2 * freq G x := by
  obtain ⟨y, u, v, hyu, hyv, huv, rfl, rfl⟩ := pair_inter_nonempty hc1 hc2 hne12 hi12
  obtain ⟨p, q, hpq, rfl⟩ := card_two_eq_pair hc3
  let e : Fin 6 → α := ![a, u, y, v, p, q]
  have he : Function.Injective e := by
    intro i j hij
    simp only [mem_insert, mem_singleton, not_or] at ha1 ha2 ha3
    simp only [disjoint_left, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
      not_or] at hd13 hd23
    fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  have h1 : ({e 0, e 1, e 2} : Finset α) ∈ G := by
    convert hA using 1; ext t; simp [e]; tauto
  have h2 : ({e 0, e 2, e 3} : Finset α) ∈ G := by simpa [e] using hB
  have h3 : ({e 0, e 4, e 5} : Finset α) ∈ G := by simpa [e] using hC
  obtain ⟨x, hx, hfreq⟩ := majority_p3k2 hcl he h1 h2 h3
  refine ⟨x, ?_, hfreq⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  fin_cases i <;> simp [e]

private theorem majority_two_inter {G : Finset (Finset α)} (hcl : UnionClosed G)
    {a : α} {E₁ E₂ E₃ : Finset α}
    (hA : insert a E₁ ∈ G) (hB : insert a E₂ ∈ G) (hC : insert a E₃ ∈ G)
    (ha1 : a ∉ E₁) (ha2 : a ∉ E₂) (ha3 : a ∉ E₃)
    (hc1 : E₁.card = 2) (hc2 : E₂.card = 2) (hc3 : E₃.card = 2)
    (hne12 : E₁ ≠ E₂) (hne23 : E₂ ≠ E₃)
    (hi12 : (E₁ ∩ E₂).Nonempty) (hi23 : (E₂ ∩ E₃).Nonempty) (hd13 : Disjoint E₁ E₃) :
    ∃ x ∈ insert a (E₁ ∪ E₂ ∪ E₃), G.card ≤ 2 * freq G x := by
  obtain ⟨y, u, v, hyu, hyv, huv, rfl, rfl⟩ := pair_inter_nonempty hc1 hc2 hne12 hi12
  obtain ⟨z, hz⟩ := hi23
  obtain ⟨hz2, hz3⟩ := mem_inter.1 hz
  have hzy : z ≠ y := fun h => by
    subst h; exact disjoint_left.1 hd13 (by simp) hz3
  have hzv : z = v := by
    simp only [mem_insert, mem_singleton] at hz2
    rcases hz2 with rfl | rfl
    · exact absurd rfl hzy
    · rfl
  rcases hzv with rfl
  have hv3 : z ∈ E₃ := hz3
  have hc3' : (E₃.erase z).card = 1 := by rw [card_erase_of_mem hv3, hc3]
  obtain ⟨w, hw⟩ := card_eq_one.1 hc3'
  have hvw : z ≠ w := fun h => by
    subst h
    have : z ∈ E₃.erase z := by rw [hw]; simp
    exact (mem_erase.1 this).1 rfl
  have hE3 : E₃ = {z, w} := by rw [← insert_erase hv3, hw]
  subst hE3
  have _ := hne23
  let e : Fin 5 → α := ![a, u, y, z, w]
  have he : Function.Injective e := by
    intro i j hij
    simp only [mem_insert, mem_singleton, not_or] at ha1 ha2 ha3
    simp only [disjoint_left, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
      not_or] at hd13
    fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  have h1 : ({e 0, e 1, e 2} : Finset α) ∈ G := by
    convert hA using 1; ext t; simp [e]; tauto
  have h2 : ({e 0, e 2, e 3} : Finset α) ∈ G := by simpa [e] using hB
  have h3 : ({e 0, e 3, e 4} : Finset α) ∈ G := by simpa [e] using hC
  obtain ⟨x, hx, hfreq⟩ := majority_p4 hcl he h1 h2 h3
  refine ⟨x, ?_, hfreq⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  fin_cases i <;> simp [e]

private theorem majority_three_inter {G : Finset (Finset α)} (hcl : UnionClosed G)
    {a : α} {E₁ E₂ E₃ : Finset α}
    (hA : insert a E₁ ∈ G) (hB : insert a E₂ ∈ G) (hC : insert a E₃ ∈ G)
    (ha1 : a ∉ E₁) (ha2 : a ∉ E₂) (ha3 : a ∉ E₃)
    (hc1 : E₁.card = 2) (hc2 : E₂.card = 2) (hc3 : E₃.card = 2)
    (hne12 : E₁ ≠ E₂) (hne13 : E₁ ≠ E₃) (hne23 : E₂ ≠ E₃)
    (hi12 : (E₁ ∩ E₂).Nonempty) (hi13 : (E₁ ∩ E₃).Nonempty) (hi23 : (E₂ ∩ E₃).Nonempty) :
    ∃ x ∈ insert a (E₁ ∪ E₂ ∪ E₃), G.card ≤ 2 * freq G x := by
  obtain ⟨y, u, v, hyu, hyv, huv, rfl, rfl⟩ := pair_inter_nonempty hc1 hc2 hne12 hi12
  by_cases hy3 : y ∈ E₃
  · have hc3' : (E₃.erase y).card = 1 := by rw [card_erase_of_mem hy3, hc3]
    obtain ⟨w, hw⟩ := card_eq_one.1 hc3'
    have hyw : y ≠ w := fun h => by
      subst h
      have : y ∈ E₃.erase y := by rw [hw]; simp
      exact (mem_erase.1 this).1 rfl
    have hE3 : E₃ = {y, w} := by rw [← insert_erase hy3, hw]
    subst hE3
    have huw : u ≠ w := fun h => by subst h; exact hne13 rfl
    have hvw : v ≠ w := fun h => by subst h; exact hne23 rfl
    let e : Fin 5 → α := ![a, y, u, v, w]
    have he : Function.Injective e := by
      intro i j hij
      simp only [mem_insert, mem_singleton, not_or] at ha1 ha2 ha3
      fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
        first | rfl | exact absurd hij (by tauto)
    have h1 : ({e 0, e 1, e 2} : Finset α) ∈ G := by simpa [e] using hA
    have h2 : ({e 0, e 1, e 3} : Finset α) ∈ G := by simpa [e] using hB
    have h3 : ({e 0, e 1, e 4} : Finset α) ∈ G := by simpa [e] using hC
    obtain ⟨x, hx, hfreq⟩ := majority_k13 hcl he h1 h2 h3
    refine ⟨x, ?_, hfreq⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    fin_cases i <;> simp [e]
  · obtain ⟨p, hp⟩ := hi13
    obtain ⟨hp1, hp3⟩ := mem_inter.1 hp
    have hpu : p = u := by
      simp only [mem_insert, mem_singleton] at hp1
      rcases hp1 with rfl | rfl
      · exact absurd hp3 hy3
      · rfl
    rcases hpu with rfl
    obtain ⟨q, hq⟩ := hi23
    obtain ⟨hq2, hq3⟩ := mem_inter.1 hq
    have hqv : q = v := by
      simp only [mem_insert, mem_singleton] at hq2
      rcases hq2 with rfl | rfl
      · exact absurd hq3 hy3
      · rfl
    rcases hqv with rfl
    have hsub : ({p, q} : Finset α) ⊆ E₃ := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hE3 : E₃ = {p, q} :=
      (eq_of_subset_of_card_le hsub (by rw [card_pair huv, hc3])).symm
    subst hE3
    let e : Fin 4 → α := ![a, y, p, q]
    have he : Function.Injective e := by
      intro i j hij
      simp only [mem_insert, mem_singleton, not_or] at ha1 ha2 ha3
      fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
        first | rfl | exact absurd hij (by tauto)
    have h1 : ({e 0, e 1, e 2} : Finset α) ∈ G := by simpa [e] using hA
    have h2 : ({e 0, e 1, e 3} : Finset α) ∈ G := by simpa [e] using hB
    have h3 : ({e 0, e 2, e 3} : Finset α) ∈ G := by simpa [e] using hC
    obtain ⟨x, hx, hfreq⟩ := majority_k3 hcl he h1 h2 h3
    refine ⟨x, ?_, hfreq⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    fin_cases i <;> simp [e]

/-- **Vaughan's three-sets theorem (polymorphic, localized to `A ∪ B ∪ C`).** -/
theorem exists_majority_of_three_triples_common_point {G : Finset (Finset α)}
    (hcl : UnionClosed G) {a : α} {A B C : Finset α}
    (hA : A ∈ G) (hB : B ∈ G) (hC : C ∈ G)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hcA : A.card = 3) (hcB : B.card = 3) (hcC : C.card = 3)
    (haA : a ∈ A) (haB : a ∈ B) (haC : a ∈ C) :
    ∃ x ∈ A ∪ B ∪ C, G.card ≤ 2 * freq G x := by
  set E₁ := A.erase a
  set E₂ := B.erase a
  set E₃ := C.erase a
  have hAeq : insert a E₁ = A := insert_erase haA
  have hBeq : insert a E₂ = B := insert_erase haB
  have hCeq : insert a E₃ = C := insert_erase haC
  have hA' : insert a E₁ ∈ G := hAeq.symm ▸ hA
  have hB' : insert a E₂ ∈ G := hBeq.symm ▸ hB
  have hC' : insert a E₃ ∈ G := hCeq.symm ▸ hC
  have ha1 : a ∉ E₁ := notMem_erase a A
  have ha2 : a ∉ E₂ := notMem_erase a B
  have ha3 : a ∉ E₃ := notMem_erase a C
  have hc1 : E₁.card = 2 := by rw [card_erase_of_mem haA, hcA]
  have hc2 : E₂.card = 2 := by rw [card_erase_of_mem haB, hcB]
  have hc3 : E₃.card = 2 := by rw [card_erase_of_mem haC, hcC]
  have hne12 : E₁ ≠ E₂ := fun h => hAB (by rw [← hAeq, ← hBeq, h])
  have hne13 : E₁ ≠ E₃ := fun h => hAC (by rw [← hAeq, ← hCeq, h])
  have hne23 : E₂ ≠ E₃ := fun h => hBC (by rw [← hBeq, ← hCeq, h])
  have hunion : ∀ X Y Z : Finset α, insert a (X ∪ Y ∪ Z) =
      insert a X ∪ insert a Y ∪ insert a Z := fun X Y Z => by ext t; simp
  have hABC : insert a (E₁ ∪ E₂ ∪ E₃) = A ∪ B ∪ C := by rw [hunion, hAeq, hBeq, hCeq]
  have hswap : ∀ {X Y Z : Finset α},
      (∃ x ∈ insert a (X ∪ Y ∪ Z), G.card ≤ 2 * freq G x) →
      (insert a (X ∪ Y ∪ Z) = A ∪ B ∪ C) →
      ∃ x ∈ A ∪ B ∪ C, G.card ≤ 2 * freq G x := fun ⟨x, hx, hf⟩ heq => ⟨x, heq ▸ hx, hf⟩
  by_cases h12 : (E₁ ∩ E₂).Nonempty
  · by_cases h13 : (E₁ ∩ E₃).Nonempty
    · by_cases h23 : (E₂ ∩ E₃).Nonempty
      · exact hswap (majority_three_inter hcl hA' hB' hC' ha1 ha2 ha3 hc1 hc2 hc3
          hne12 hne13 hne23 h12 h13 h23) hABC
      · have hd23 : Disjoint E₂ E₃ :=
          disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h23)
        exact hswap (majority_two_inter hcl hB' hA' hC' ha2 ha1 ha3 hc2 hc1 hc3
          hne12.symm hne13 (by rwa [inter_comm]) h13 hd23)
          (by rw [hunion, hAeq, hBeq, hCeq]; ext t; simp; tauto)
    · have hd13 : Disjoint E₁ E₃ := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h13)
      by_cases h23 : (E₂ ∩ E₃).Nonempty
      · exact hswap (majority_two_inter hcl hA' hB' hC' ha1 ha2 ha3 hc1 hc2 hc3
          hne12 hne23 h12 h23 hd13) hABC
      · have hd23 : Disjoint E₂ E₃ :=
          disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h23)
        exact hswap (majority_one_inter hcl hA' hB' hC' ha1 ha2 ha3 hc1 hc2 hc3
          hne12 h12 hd13 hd23) hABC
  · have hd12 : Disjoint E₁ E₂ := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h12)
    by_cases h13 : (E₁ ∩ E₃).Nonempty
    · by_cases h23 : (E₂ ∩ E₃).Nonempty
      · exact hswap (majority_two_inter hcl hA' hC' hB' ha1 ha3 ha2 hc1 hc3 hc2
          hne13 hne23.symm h13 (by rwa [inter_comm]) hd12)
          (by rw [hunion, hAeq, hBeq, hCeq]; ext t; simp; tauto)
      · have hd23 : Disjoint E₂ E₃ :=
          disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h23)
        exact hswap (majority_one_inter hcl hA' hC' hB' ha1 ha3 ha2 hc1 hc3 hc2
          hne13 h13 hd12 hd23.symm)
          (by rw [hunion, hAeq, hBeq, hCeq]; ext t; simp; tauto)
    · have hd13 : Disjoint E₁ E₃ := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h13)
      by_cases h23 : (E₂ ∩ E₃).Nonempty
      · exact hswap (majority_one_inter hcl hB' hC' hA' ha2 ha3 ha1 hc2 hc3 hc1
          hne23 h23 hd12.symm hd13.symm)
          (by rw [hunion, hAeq, hBeq, hCeq]; ext t; simp; tauto)
      · have hd23 : Disjoint E₂ E₃ :=
          disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h23)
        exact hswap (majority_disj_all hcl hA' hB' hC' ha1 ha2 ha3 hc1 hc2 hc3
          hd12 hd13 hd23) hABC

end FiveTypes

end Vaughan

/-- **Vaughan's three-sets theorem (`VaughanThree`)**, proved unconditionally from Poonen's
weight-share criterion and five kernel-verified branch-and-bound certificates. -/
theorem vaughanThree : VaughanThree := by
  intro G hcl a A hA B hB C hC hAB hAC hBC hcA hcB hcC haA haB haC
  obtain ⟨x, -, hx⟩ := Vaughan.exists_majority_of_three_triples_common_point
    hcl hA hB hC hAB hAC hBC hcA hcB hcC haA haB haC
  exact ⟨x, hx⟩

end FranklHeightSix
