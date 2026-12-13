import MathProofs.FranklHeightSix.Published.VaughanThree
import Mathlib.Data.Nat.Choose.Basic

/-!
# Foundations for Bošnjak–Marković (2008): `FC(3, 5) = 3`, level counting, and `n ≤ 11 → n = 11`

Formalizes Section 1–2 of Bošnjak & Marković (2008, *The 11-element case of Frankl's conjecture*,
Electronic Journal of Combinatorics 15 #R88):

* `exists_majority_of_card_one`, `exists_majority_of_card_two`: Lemma 2.2 (singletons and doublets
  are FC-families).
* `prop2_3` and `exists_majority_of_three_triples_in_five`: Proposition 2.3 (396-node kernel `rfl`
  certificate) and Theorem 2.1 (`FC(3, 5) = 3`, combining `VaughanThree` and `prop2_3`).
* `level_bipartite_bound` and `level_succ_bound`: Lemma 2.3 (bipartite double-counting between
  levels `k < l < m` of an `S`-hypercube slice).
* `exists_majority_of_le_eleven_of_eq_eleven`: adding `∅` and duplicating an element reduces any
  union-closed family with a nonempty member and `|ground G| ≤ 11` to a counterexample `BM11Ctx`
  with `∅ ∈ F` and `|ground F| = 11`.
* `BM11Ctx.absurd_of_slice_sum_nonneg` and `BM11Ctx.slice_share_ge_of_checkSSN`: weighted
  `S`-hypercube accounting and bitmask `checkSSN` bridge for Section 3.
-/

namespace FranklHeightSix

namespace BM11

open Finset Poonen VaughanCert Vaughan

/-! ### 1. Singletons and doublets (Lemma 2.2) -/

section SmallFC

variable {α : Type*} [DecidableEq α]

/-- **Lemma 2.2 (singleton case).** A union-closed family with `{a}` has `|G| ≤ 2 * freq G a`. -/
theorem exists_majority_of_card_one {G : Finset (Finset α)} (hcl : UnionClosed G)
    {a : α} (ha : ({a} : Finset α) ∈ G) : G.card ≤ 2 * freq G a := by
  have hinj : Set.InjOn (insert a) ((G.filter (a ∉ ·) : Finset (Finset α)) : Set (Finset α)) := by
    intro A hA B hB hAB
    have haA : a ∉ A := (mem_filter.1 hA).2
    have haB : a ∉ B := (mem_filter.1 hB).2
    have := congrArg (fun S => S.erase a) hAB
    simpa [erase_insert haA, erase_insert haB] using this
  have hmaps : Set.MapsTo (insert a) ((G.filter (a ∉ ·) : Finset (Finset α)) : Set (Finset α))
      ((G.filter (a ∈ ·) : Finset (Finset α)) : Set (Finset α)) := by
    intro A hA
    have hAG : A ∈ G := (mem_filter.1 hA).1
    refine mem_filter.2 ⟨?_, mem_insert_self a A⟩
    have : insert a A = {a} ∪ A := by ext t; simp
    rw [this]; exact hcl _ ha _ hAG
  have hle : (G.filter (a ∉ ·)).card ≤ freq G a :=
    card_le_card_of_injOn (insert a) hmaps hinj
  have hadd := freq_add_avoid G a
  omega

/-- **Lemma 2.2 (doublet case).** A union-closed family containing `{a, b}` (`a ≠ b`) has a
majority element in `{a, b}`. -/
theorem exists_majority_of_card_two {G : Finset (Finset α)} (hcl : UnionClosed G)
    {a b : α} (hab : a ≠ b) (hmem : ({a, b} : Finset α) ∈ G) :
    ∃ x ∈ ({a, b} : Finset α), G.card ≤ 2 * freq G x := by
  let S : Finset α := {a, b}
  have hS : S = {a, b} := rfl
  refine exists_majority_of_slice_nonneg (𝒜 := {S}) (S := S) (w := fun _ => 1) hcl
    (by intro A hA; simp only [mem_singleton] at hA; rwa [hA])
    (by intro A hA; simp only [mem_singleton] at hA; rw [hA])
    (by simp [S, card_pair hab]) ?_
  intro B hBsub hBne _ hBA
  obtain ⟨X₀, hX₀⟩ := hBne
  have htop : S ∈ B := by
    have hu := hBA X₀ hX₀ S (mem_singleton_self S)
    have hsub : X₀ ⊆ S := mem_powerset.1 (hBsub hX₀)
    rwa [union_eq_right.2 hsub] at hu
  have hsh : ∀ X ∈ B, setShare S (fun _ => 1) X = 2 * (X.card : ℤ) - 2 := by
    intro X hX
    have hsub : X ⊆ S := mem_powerset.1 (hBsub hX)
    simp only [setShare, inter_eq_left.2 hsub, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one,
      S, card_pair hab, Nat.cast_ofNat]
  rw [sum_congr rfl hsh]
  have htop_val : (2 * (S.card : ℤ) - 2) = 2 := by simp [S, card_pair hab]
  by_cases h0 : (∅ : Finset α) ∈ B
  · have hne0 : (∅ : Finset α) ≠ S := (insert_ne_empty a {b}).symm
    have hsub2 : ({∅, S} : Finset (Finset α)) ⊆ B := by
      intro X hX; simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    rw [← sum_sdiff hsub2]
    have hpair : ∑ X ∈ ({∅, S} : Finset (Finset α)), (2 * (X.card : ℤ) - 2) = 0 := by
      rw [sum_pair hne0, card_empty, htop_val]; norm_num
    have hrest : 0 ≤ ∑ X ∈ B \ {∅, S}, (2 * (X.card : ℤ) - 2) := by
      refine Finset.sum_nonneg fun X hX => ?_
      have hne : X ≠ ∅ := fun h => by
        have := (mem_sdiff.1 hX).2; simp [h] at this
      have hpos : 1 ≤ X.card := card_pos.2 (nonempty_iff_ne_empty.2 hne)
      omega
    omega
  · refine Finset.sum_nonneg fun X hX => ?_
    have hne : X ≠ ∅ := fun h => h0 (h ▸ hX)
    have hpos : 1 ≤ X.card := card_pos.2 (nonempty_iff_ne_empty.2 hne)
    omega

/-! ### 2. Proposition 2.3 and Theorem 2.1 (`FC(3, 5) = 3`) -/

def A_prop23 : List ℕ := [7, 11, 15, 28, 31]
def ord_prop23 : List ℕ :=
  [0, 16, 1, 2, 4, 8, 17, 18, 20, 24, 3, 5, 6, 9, 10, 12,
   19, 21, 22, 25, 26, 28, 7, 11, 13, 14, 23, 27, 29, 30, 15, 31]
def wt2_prop23 (x : ℕ) : ℕ := 2 * wt5 2 2 2 2 1 x

private theorem huc_prop23 : ∀ a ∈ A_prop23, ∀ b ∈ A_prop23, Nat.lor a b ∈ A_prop23 := by decide
private theorem hord_prop23 : ∀ x < 32, x ∈ ord_prop23 := fun x hx => by
  have : ∀ i : Fin 32, i.val ∈ ord_prop23 := by decide
  exact this ⟨x, hx⟩
private theorem cert_prop23 :
    checkSSN A_prop23 (shPos wt2_prop23 9) (shNeg wt2_prop23 9) [] 0 0 0
      (mkNegF (shNeg wt2_prop23 9) 0 ord_prop23) = true := rfl

theorem prop23_codes_nonneg {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B)
    (h28 : ∀ x ∈ B, Nat.lor x 28 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt2_prop23 x : ℤ) - 9) := by
  have h15 := closed_with_lor h7 h11
  have hA : ∀ x ∈ B, ∀ a ∈ A_prop23, Nat.lor x a ∈ B := by
    intro x hx a ha
    simp only [A_prop23, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact h7 x hx
    · exact h11 x hx
    · exact h15 x hx
    · exact h28 x hx
    · exact closed_with_lor h15 h28 x hx
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_prop23 hord_prop23 cert_prop23
    hBlt hBne hBuc hA (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

/-- **Proposition 2.3 (Morris 2006 / Bošnjak–Marković 2008).** If `{a, b, c}, {a, b, d}, {c, d, e}`
belong to a union-closed family `G` (for five distinct elements), then some element of
`{a, b, c, d, e}` belongs to at least half of `G`. -/
theorem prop2_3 {G : Finset (Finset α)} (hcl : UnionClosed G)
    {e : Fin 5 → α} (he : Function.Injective e)
    (h1 : ({e 0, e 1, e 2} : Finset α) ∈ G)
    (h2 : ({e 0, e 1, e 3} : Finset α) ∈ G)
    (h3 : ({e 2, e 3, e 4} : Finset α) ∈ G) :
    ∃ x ∈ univ.image e, G.card ≤ 2 * freq G x := by
  let w : Fin 5 → ℕ := ![2, 2, 2, 2, 1]
  refine exists_majority_of_codes_nonneg (𝒜 := {{e 0, e 1, e 2}, {e 0, e 1, e 3}, {e 2, e 3, e 4}})
    (A := [7, 11, 28]) (w := w) (sh := fun x => (wt2_prop23 x : ℤ) - 9) he hcl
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
      · refine ⟨{e 2, e 3, e 4}, by simp, triple_subset_image e 2 3 4, ?_⟩
        rw [pullFin_triple he]; decide)
    (by decide)
    (fun s => by
      have hw : wt5 2 2 2 2 1 (encFin s) = ∑ i ∈ s, w i := sum_fin_eq_wt5 2 2 2 2 1 s
      have hW : ∑ i : Fin 5, (w i : ℤ) = 9 := by decide
      simp only [wt2_prop23, hw, hW]; push_cast; ring)
    (fun codes hlt hne huc hA =>
      prop23_codes_nonneg hlt hne huc
        (fun x hx => hA x hx 7 (by simp))
        (fun x hx => hA x hx 11 (by simp))
        (fun x hx => hA x hx 28 (by simp)))

/-- **Theorem 2.1 (`FC(3, 5) = 3`, Morris 2006 / Bošnjak–Marković 2008).** If a union-closed family
contains three distinct 3-element subsets of a 5-element set `S`, then some element of `S` lies in
at least half of the family. -/
theorem exists_majority_of_three_triples_in_five {G : Finset (Finset α)} (hcl : UnionClosed G)
    {S A B C : Finset α} (hS : S.card = 5)
    (hA : A ∈ G) (hB : B ∈ G) (hC : C ∈ G)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hCS : C ⊆ S)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hcA : A.card = 3) (hcB : B.card = 3) (hcC : C.card = 3) :
    ∃ x ∈ S, G.card ≤ 2 * freq G x := by
  by_cases hcom : (A ∩ B ∩ C).Nonempty
  · obtain ⟨a, ha⟩ := hcom
    simp only [mem_inter] at ha
    obtain ⟨x, hx, hfreq⟩ := exists_majority_of_three_triples_common_point hcl hA hB hC
      hAB hAC hBC hcA hcB hcC ha.1.1 ha.1.2 ha.2
    refine ⟨x, ?_, hfreq⟩
    simp only [mem_union] at hx
    rcases hx with (h | h) | h
    · exact hAS h
    · exact hBS h
    · exact hCS h
  · have hno : ∀ x, x ∈ A → x ∈ B → x ∉ C := fun x hxA hxB hxC =>
      hcom ⟨x, mem_inter.2 ⟨mem_inter.2 ⟨hxA, hxB⟩, hxC⟩⟩
    have hp_helper : ∀ {P Q R : Finset α}, P ∈ G → Q ∈ G → R ∈ G →
        P ⊆ S → Q ⊆ S → R ⊆ S → P ≠ Q → P.card = 3 → Q.card = 3 → R.card = 3 →
        (∀ x, x ∈ P → x ∈ Q → x ∉ R) → (P ∩ Q).card = 2 →
        ∃ x ∈ S, G.card ≤ 2 * freq G x := by
      intro P Q R hP hQ hR hPS hQS hRS hPQ hcP hcQ hcR hdisj hinter
      obtain ⟨a, b, hab, hPQeq⟩ := card_eq_two.1 hinter
      have haP : a ∈ P := (mem_inter.1 (hPQeq ▸ mem_insert_self a {b})).1
      have haQ : a ∈ Q := (mem_inter.1 (hPQeq ▸ mem_insert_self a {b})).2
      have hbP : b ∈ P := (mem_inter.1 (hPQeq ▸ mem_insert_of_mem (mem_singleton_self b))).1
      have hbQ : b ∈ Q := (mem_inter.1 (hPQeq ▸ mem_insert_of_mem (mem_singleton_self b))).2
      have hP1 : ((P.erase a).erase b).card = 1 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hbP⟩), card_erase_of_mem haP, hcP]
      have hQ1 : ((Q.erase a).erase b).card = 1 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hbQ⟩), card_erase_of_mem haQ, hcQ]
      obtain ⟨c, hc⟩ := card_eq_one.1 hP1
      obtain ⟨d, hd⟩ := card_eq_one.1 hQ1
      have hcMem : c ∈ (P.erase a).erase b := hc ▸ mem_singleton_self c
      have hdMem : d ∈ (Q.erase a).erase b := hd ▸ mem_singleton_self d
      have hcb : c ≠ b := (mem_erase.1 hcMem).1
      have hca : c ≠ a := (mem_erase.1 (mem_erase.1 hcMem).2).1
      have hcP' : c ∈ P := (mem_erase.1 (mem_erase.1 hcMem).2).2
      have hdb : d ≠ b := (mem_erase.1 hdMem).1
      have hda : d ≠ a := (mem_erase.1 (mem_erase.1 hdMem).2).1
      have hdQ' : d ∈ Q := (mem_erase.1 (mem_erase.1 hdMem).2).2
      have hPeq : P = {a, b, c} := by
        have h1 : insert b ((P.erase a).erase b) = P.erase a :=
          insert_erase (mem_erase.2 ⟨hab.symm, hbP⟩)
        rw [← insert_erase haP, ← h1, hc]
      have hQeq : Q = {a, b, d} := by
        have h1 : insert b ((Q.erase a).erase b) = Q.erase a :=
          insert_erase (mem_erase.2 ⟨hab.symm, hbQ⟩)
        rw [← insert_erase haQ, ← h1, hd]
      have hcd : c ≠ d := fun h => hPQ (by rw [hPeq, hQeq, h])
      have hRsub : R ⊆ S \ {a, b} := by
        intro x hxR
        refine mem_sdiff.2 ⟨hRS hxR, fun hxab => ?_⟩
        simp only [mem_insert, mem_singleton] at hxab
        rcases hxab with h | h
        · exact hdisj a haP haQ (h ▸ hxR)
        · exact hdisj b hbP hbQ (h ▸ hxR)
      have habS : ({a, b} : Finset α) ⊆ S := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hPS haP
        · exact hPS hbP
      have hcardS : (S \ {a, b}).card = 3 := by
        rw [card_sdiff, inter_eq_left.2 habS, hS, card_pair hab]
      have hReq : R = S \ {a, b} := eq_of_subset_of_card_le hRsub (by omega)
      have hcR_mem : c ∈ R := hReq ▸ mem_sdiff.2 ⟨hPS hcP', by simp [hca, hcb]⟩
      have hdR_mem : d ∈ R := hReq ▸ mem_sdiff.2 ⟨hQS hdQ', by simp [hda, hdb]⟩
      have hR1 : ((R.erase c).erase d).card = 1 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨hcd.symm, hdR_mem⟩), card_erase_of_mem hcR_mem, hcR]
      obtain ⟨e₀, he₀⟩ := card_eq_one.1 hR1
      have heMem : e₀ ∈ (R.erase c).erase d := he₀ ▸ mem_singleton_self e₀
      have hed : e₀ ≠ d := (mem_erase.1 heMem).1
      have hec : e₀ ≠ c := (mem_erase.1 (mem_erase.1 heMem).2).1
      have heR : e₀ ∈ R := (mem_erase.1 (mem_erase.1 heMem).2).2
      have hea : e₀ ≠ a := fun h => hdisj a haP haQ (h ▸ heR)
      have heb : e₀ ≠ b := fun h => hdisj b hbP hbQ (h ▸ heR)
      have hReq2 : R = {c, d, e₀} := by
        have h1 : insert d ((R.erase c).erase d) = R.erase c :=
          insert_erase (mem_erase.2 ⟨hcd.symm, hdR_mem⟩)
        rw [← insert_erase hcR_mem, ← h1, he₀]
      let f : Fin 5 → α := ![a, b, c, d, e₀]
      have hf : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
          first | rfl | exact absurd hij (by tauto)
      have hf1 : ({f 0, f 1, f 2} : Finset α) ∈ G := by simpa [f, ← hPeq] using hP
      have hf2 : ({f 0, f 1, f 3} : Finset α) ∈ G := by simpa [f, ← hQeq] using hQ
      have hf3 : ({f 2, f 3, f 4} : Finset α) ∈ G := by simpa [f, ← hReq2] using hR
      obtain ⟨x, hx, hfreq⟩ := prop2_3 hcl hf hf1 hf2 hf3
      refine ⟨x, ?_, hfreq⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      fin_cases i <;> dsimp [f]
      · exact hPS haP
      · exact hPS hbP
      · exact hPS hcP'
      · exact hQS hdQ'
      · exact hRS heR
    -- At least one pair among A, B, C meets in 2 elements (since all three lie in the 5-set S
    -- and A ∩ B ∩ C = ∅: if |A ∩ B| = 1 then C avoids A ∩ B, so |C ∩ (A \ B)| + |C ∩ (B \ A)| = 3)
    have hAB_le : (A ∩ B).card ≤ 2 := by
      have : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
      by_contra hgt
      have heq : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
      have hsub : A ⊆ B := heq ▸ inter_subset_right
      exact hAB (eq_of_subset_of_card_le hsub (by omega))
    have hAC_le : (A ∩ C).card ≤ 2 := by
      have : (A ∩ C).card ≤ A.card := card_le_card inter_subset_left
      by_contra hgt
      have heq : A ∩ C = A := eq_of_subset_of_card_le inter_subset_left (by omega)
      have hsub : A ⊆ C := heq ▸ inter_subset_right
      exact hAC (eq_of_subset_of_card_le hsub (by omega))
    have hBC_le : (B ∩ C).card ≤ 2 := by
      have : (B ∩ C).card ≤ B.card := card_le_card inter_subset_left
      by_contra hgt
      have heq : B ∩ C = B := eq_of_subset_of_card_le inter_subset_left (by omega)
      have hsub : B ⊆ C := heq ▸ inter_subset_right
      exact hBC (eq_of_subset_of_card_le hsub (by omega))
    have hsum : 3 ≤ (A ∩ B).card + (A ∩ C).card + (B ∩ C).card := by
      have hAB_ge : 1 ≤ (A ∩ B).card := by
        have h1 := card_union_add_card_inter A B
        have h2 : (A ∪ B).card ≤ 5 := (card_le_card (union_subset hAS hBS)).trans hS.le
        omega
      have hAC_ge : 1 ≤ (A ∩ C).card := by
        have h1 := card_union_add_card_inter A C
        have h2 : (A ∪ C).card ≤ 5 := (card_le_card (union_subset hAS hCS)).trans hS.le
        omega
      have hBC_ge : 1 ≤ (B ∩ C).card := by
        have h1 := card_union_add_card_inter B C
        have h2 : (B ∪ C).card ≤ 5 := (card_le_card (union_subset hBS hCS)).trans hS.le
        omega
      omega
    have hge4 : 4 ≤ (A ∩ B).card + (A ∩ C).card + (B ∩ C).card := by
      by_contra hlt
      have h1 : (A ∩ B).card = 1 := by
        have hAB_ge : 1 ≤ (A ∩ B).card := by
          have := card_union_add_card_inter A B
          have : (A ∪ B).card ≤ 5 := (card_le_card (union_subset hAS hBS)).trans hS.le
          omega
        have hAC_ge : 1 ≤ (A ∩ C).card := by
          have := card_union_add_card_inter A C
          have : (A ∪ C).card ≤ 5 := (card_le_card (union_subset hAS hCS)).trans hS.le
          omega
        have hBC_ge : 1 ≤ (B ∩ C).card := by
          have := card_union_add_card_inter B C
          have : (B ∪ C).card ≤ 5 := (card_le_card (union_subset hBS hCS)).trans hS.le
          omega
        omega
      have hABu : A ∪ B = S := eq_of_subset_of_card_le (union_subset hAS hBS) (by
        have := card_union_add_card_inter A B; omega)
      have hCsub : C ⊆ (A ∩ C) ∪ (B ∩ C) := by
        intro x hxC
        have hxS : x ∈ A ∪ B := hABu.symm ▸ hCS hxC
        simp only [mem_union, mem_inter] at hxS ⊢
        rcases hxS with h | h
        · exact Or.inl ⟨h, hxC⟩
        · exact Or.inr ⟨h, hxC⟩
      have hdisjC : Disjoint (A ∩ C) (B ∩ C) := by
        rw [disjoint_left]; intro x hx1 hx2
        exact hno x (mem_inter.1 hx1).1 (mem_inter.1 hx2).1 (mem_inter.1 hx1).2
      have hC3 : 3 ≤ (A ∩ C).card + (B ∩ C).card := by
        rw [← card_union_of_disjoint hdisjC]
        exact hcC ▸ card_le_card hCsub
      omega
    rcases (show (A ∩ B).card = 2 ∨ (A ∩ C).card = 2 ∨ (B ∩ C).card = 2 by omega) with
      h | h | h
    · exact hp_helper hA hB hC hAS hBS hCS hAB hcA hcB hcC hno h
    · exact hp_helper hA hC hB hAS hCS hBS hAC hcA hcC hcB
        (fun x hxA hxC hxB => hno x hxA hxB hxC) h
    · exact hp_helper hB hC hA hBS hCS hAS hBC hcB hcC hcA
        (fun x hxB hxC hxA => hno x hxA hxB hxC) h

/-! ### 3. Level bipartite double-counting (Lemma 2.3) -/

/-- **Bošnjak–Marković Lemma 2.3 (inequality (1)).** For a subfamily `B ⊆ S.powerset` (`|S| = m`)
and `k < l < m`, if every `l`-subset of `S` in `B` contains at most `u` `k`-subsets in `B` and
every `l`-subset of `S` outside `B` contains at most `v` `k`-subsets in `B`, then
`choose (m - k) (l - k) * p_k ≤ u * p_l + v * (choose m l - p_l)`. -/
theorem level_bipartite_bound {S : Finset α} {B : Finset (Finset α)} (hB : B ⊆ S.powerset)
    {k l u v : ℕ} (hkl : k ≤ l) (_hlm : l ≤ S.card)
    (hu : ∀ L ∈ S.powersetCard l, L ∈ B → ((L.powersetCard k).filter (· ∈ B)).card ≤ u)
    (hv : ∀ L ∈ S.powersetCard l, L ∉ B → ((L.powersetCard k).filter (· ∈ B)).card ≤ v) :
    (S.card - k).choose (l - k) * (B.filter (·.card = k)).card ≤
      u * (B.filter (·.card = l)).card +
        v * (S.card.choose l - (B.filter (·.card = l)).card) := by
  set Bk := B.filter (·.card = k)
  set Bl := B.filter (·.card = l)
  set Pl := S.powersetCard l
  have hBl_sub : Bl ⊆ Pl := fun L hL => by
    obtain ⟨hLB, hLc⟩ := mem_filter.1 hL
    exact mem_powersetCard.2 ⟨mem_powerset.1 (hB hLB), hLc⟩
  -- Double count pairs `(K, L)` with `K ∈ Bk`, `L ∈ Pl`, `K ⊆ L`
  have hlhs : ∑ K ∈ Bk, (Pl.filter (K ⊆ ·)).card =
      (S.card - k).choose (l - k) * Bk.card := by
    have hdeg : ∀ K ∈ Bk, (Pl.filter (K ⊆ ·)).card = (S.card - k).choose (l - k) := by
      intro K hK
      obtain ⟨hKB, hKc⟩ := mem_filter.1 hK
      have hKS : K ⊆ S := mem_powerset.1 (hB hKB)
      have hbij : Pl.filter (K ⊆ ·) = ((S \ K).powersetCard (l - k)).image (K ∪ ·) := by
        ext L
        simp only [Pl, mem_filter, mem_powersetCard, mem_image]
        constructor
        · rintro ⟨⟨hLS, hLc⟩, hKL⟩
          refine ⟨L \ K, ⟨sdiff_subset_sdiff hLS subset_rfl, ?_⟩, union_sdiff_of_subset hKL⟩
          rw [card_sdiff, inter_eq_left.2 hKL, hLc, hKc]
        · rintro ⟨T, ⟨hTSK, hTc⟩, rfl⟩
          have hdisj : Disjoint K T := disjoint_sdiff.mono_right hTSK
          refine ⟨⟨union_subset hKS (hTSK.trans sdiff_subset), ?_⟩, subset_union_left⟩
          rw [card_union_of_disjoint hdisj, hKc, hTc]; omega
      rw [hbij, card_image_of_injOn, card_powersetCard, card_sdiff, inter_eq_left.2 hKS, hKc]
      intro T₁ hT₁ T₂ hT₂ hEq
      have hd1 : Disjoint K T₁ := disjoint_sdiff.mono_right (mem_powersetCard.1 hT₁).1
      have hd2 : Disjoint K T₂ := disjoint_sdiff.mono_right (mem_powersetCard.1 hT₂).1
      have := congrArg (· \ K) hEq
      simpa [union_sdiff_cancel_left hd1, union_sdiff_cancel_left hd2] using this
    rw [sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_comm]
  have hswap : ∑ K ∈ Bk, (Pl.filter (K ⊆ ·)).card = ∑ L ∈ Pl, (Bk.filter (· ⊆ L)).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  have hrhs : ∑ L ∈ Pl, (Bk.filter (· ⊆ L)).card ≤
      u * Bl.card + v * (S.card.choose l - Bl.card) := by
    have hsplit : ∑ L ∈ Pl, (Bk.filter (· ⊆ L)).card =
        (∑ L ∈ Bl, (Bk.filter (· ⊆ L)).card) + (∑ L ∈ Pl \ Bl, (Bk.filter (· ⊆ L)).card) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hBl_sub]
    have hfilt : ∀ L ∈ Pl, Bk.filter (· ⊆ L) = (L.powersetCard k).filter (· ∈ B) := by
      intro L _
      ext K; simp only [Bk, mem_filter, mem_powersetCard]; tauto
    have h1 : ∑ L ∈ Bl, (Bk.filter (· ⊆ L)).card ≤ u * Bl.card := by
      calc
        ∑ L ∈ Bl, (Bk.filter (· ⊆ L)).card
            ≤ ∑ _L ∈ Bl, u := sum_le_sum fun L hL => by
              rw [hfilt L (hBl_sub hL)]
              exact hu L (hBl_sub hL) (mem_filter.1 hL).1
        _ = u * Bl.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ L ∈ Pl \ Bl, (Bk.filter (· ⊆ L)).card ≤ v * (S.card.choose l - Bl.card) := by
      calc
        ∑ L ∈ Pl \ Bl, (Bk.filter (· ⊆ L)).card
            ≤ ∑ _L ∈ Pl \ Bl, v := sum_le_sum fun L hL => by
              obtain ⟨hLPl, hLnBl⟩ := mem_sdiff.1 hL
              rw [hfilt L hLPl]
              refine hv L hLPl fun hLB => hLnBl (mem_filter.2 ⟨hLB, (mem_powersetCard.1 hLPl).2⟩)
        _ = v * (Pl \ Bl).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = v * (S.card.choose l - Bl.card) := by
          rw [card_sdiff, inter_eq_left.2 hBl_sub, card_powersetCard]
    omega
  omega

/-- **Bošnjak–Marković Lemma 2.3 (inequality (2)).** For any union-closed `B ⊆ S.powerset` and
`k < |S|`, `(m - k) * p_k ≤ k * p_{k+1} + choose m (k + 1)`. -/
theorem level_succ_bound {S : Finset α} {B : Finset (Finset α)} (hB : B ⊆ S.powerset)
    (huc : UnionClosed B) {k : ℕ} (hk : k + 1 ≤ S.card) :
    (S.card - k) * (B.filter (·.card = k)).card ≤
      k * (B.filter (·.card = k + 1)).card + S.card.choose (k + 1) := by
  have h := level_bipartite_bound hB (k := k) (l := k + 1) (u := k + 1) (v := 1)
    (by omega) hk
    (fun L hL _ => (card_le_card (filter_subset _ _)).trans (by
      rw [card_powersetCard, (mem_powersetCard.1 hL).2, Nat.choose_succ_self_right]))
    (fun L hL hLnB => by
      by_contra hgt
      have h2 : 2 ≤ ((L.powersetCard k).filter (· ∈ B)).card := by omega
      obtain ⟨A₁, hA₁, A₂, hA₂, hne⟩ := one_lt_card.1 h2
      obtain ⟨hA₁p, hA₁B⟩ := mem_filter.1 hA₁
      obtain ⟨hA₂p, hA₂B⟩ := mem_filter.1 hA₂
      obtain ⟨hA₁L, hA₁c⟩ := mem_powersetCard.1 hA₁p
      obtain ⟨hA₂L, hA₂c⟩ := mem_powersetCard.1 hA₂p
      have hsub : A₁ ∪ A₂ ⊆ L := union_subset hA₁L hA₂L
      have hlt : A₁.card < (A₁ ∪ A₂).card := by
        refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun heq => hne ?_⟩)
        have : A₂ ⊆ A₁ := heq ▸ subset_union_right
        exact (eq_of_subset_of_card_le this (by omega)).symm
      have heq : A₁ ∪ A₂ = L := eq_of_subset_of_card_le hsub (by
        have := (mem_powersetCard.1 hL).2; omega)
      exact hLnB (heq ▸ huc A₁ hA₁B A₂ hA₂B))
  rw [show k + 1 - k = 1 by omega, Nat.choose_one_right, one_mul] at h
  have hle : (B.filter (·.card = k + 1)).card ≤ S.card.choose (k + 1) := by
    calc
      (B.filter (·.card = k + 1)).card
          ≤ (S.powersetCard (k + 1)).card := card_le_card fun L hL => by
            obtain ⟨hLB, hLc⟩ := mem_filter.1 hL
            exact mem_powersetCard.2 ⟨mem_powerset.1 (hB hLB), hLc⟩
      _ = S.card.choose (k + 1) := card_powersetCard _ _
  have hmul : (k + 1) * (B.filter (·.card = k + 1)).card =
      k * (B.filter (·.card = k + 1)).card + (B.filter (·.card = k + 1)).card := by ring
  omega

end SmallFC

/-! ### 4. Reduction `|ground G| ≤ 11` to `∅ ∈ F` and `|ground F| = 11` -/

/-- Adding `∅` to a union-closed family preserves union-closure, ground, and non-majority. -/
theorem exists_majority_of_insert_empty {α : Type*} [DecidableEq α] {G : Finset (Finset α)}
    (h : ∃ x, (insert ∅ G).card ≤ 2 * freq (insert ∅ G) x) :
    ∃ x, G.card ≤ 2 * freq G x := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, ?_⟩
  have hfreq : freq (insert ∅ G) x = freq G x := by
    unfold freq; congr 1; ext A; simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hAG, hxA⟩
      · simp at hxA
      · exact ⟨hAG, hxA⟩
    · rintro ⟨hAG, hxA⟩; exact ⟨Or.inr hAG, hxA⟩
  have hle : G.card ≤ (insert ∅ G).card := card_le_card (subset_insert ∅ G)
  omega

/-- **Element-duplication reduction (Bošnjak–Marković Section 1).** If every union-closed family
`F : Finset (Finset ℕ)` with `∅ ∈ F` and `(ground F).card = 11` has a majority element, then so
does every union-closed family `G : Finset (Finset ℕ)` with a nonempty member and
`(ground G).card ≤ 11`. -/
theorem exists_majority_of_le_eleven_of_eq_eleven
    (h11 : ∀ F : Finset (Finset ℕ), UnionClosed F → (∅ : Finset ℕ) ∈ F →
      (ground F).card = 11 → ∃ x, F.card ≤ 2 * freq F x)
    {G : Finset (Finset ℕ)} (hcl : UnionClosed G) (hne : ∃ A ∈ G, A.Nonempty)
    (hcard : (ground G).card ≤ 11) : ∃ x, G.card ≤ 2 * freq G x := by
  refine exists_majority_of_insert_empty ?_
  set F₀ := insert (∅ : Finset ℕ) G
  have hF₀cl : UnionClosed F₀ := by
    intro A hA B hB
    simp only [F₀, mem_insert] at hA hB ⊢
    rcases hA with rfl | hA
    · simp [hB]
    · rcases hB with rfl | hB
      · simp [hA]
      · exact Or.inr (hcl A hA B hB)
  have hF₀0 : (∅ : Finset ℕ) ∈ F₀ := mem_insert_self ∅ G
  have hF₀gr : ground F₀ = ground G := by
    ext x; simp [F₀, mem_ground]
  obtain ⟨A₀, hA₀G, a₀, ha₀A₀⟩ := hne
  have ha₀U : a₀ ∈ ground F₀ := hF₀gr.symm ▸ mem_ground.2 ⟨A₀, hA₀G, ha₀A₀⟩
  set U := ground F₀
  have hUcard : U.card ≤ 11 := hF₀gr.symm ▸ hcard
  set M := (U.sup id) + 1
  set r := 11 - U.card
  set Y : Finset ℕ := (range r).image (· + M)
  have hdisj : Disjoint U Y := by
    rw [disjoint_left]; intro x hxU hxY
    obtain ⟨i, -, rfl⟩ := mem_image.1 hxY
    have hle : i + M ≤ U.sup id := le_sup (f := id) hxU
    omega
  have hYcard : Y.card = r := by
    rw [card_image_of_injective _ (fun _ _ h => by omega), card_range]
  let φ : Finset ℕ → Finset ℕ := fun A => if a₀ ∈ A then A ∪ Y else A
  have hφ_sdiff : ∀ A ∈ F₀, φ A \ Y = A := fun A hA => by
    have hAU : A ⊆ U := subset_ground hA
    have hdAY : Disjoint A Y := hdisj.mono_left hAU
    dsimp only [φ]
    split_ifs
    · exact union_sdiff_cancel_right hdAY
    · exact sdiff_eq_self_of_disjoint hdAY
  have hφ_inj : Set.InjOn φ F₀ := fun A hA B hB hAB => by
    rw [← hφ_sdiff A hA, ← hφ_sdiff B hB, hAB]
  set F₁ := F₀.image φ
  have hF₁cl : UnionClosed F₁ := by
    intro X hX Z hZ
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hX
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hZ
    refine mem_image.2 ⟨A ∪ B, hF₀cl A hA B hB, ?_⟩
    dsimp only [φ]
    by_cases haA : a₀ ∈ A <;> by_cases haB : a₀ ∈ B <;> simp [haA, haB]
    · ext t; simp; tauto
    · ext t; simp; tauto
  have hF₁0 : (∅ : Finset ℕ) ∈ F₁ := mem_image.2 ⟨∅, hF₀0, by simp [φ]⟩
  have hF₁gr : ground F₁ = U ∪ Y := by
    ext x
    simp only [F₁, mem_ground, mem_image, mem_union]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, hx⟩
      dsimp only [φ] at hx
      split_ifs at hx
      · rcases mem_union.1 hx with h | h
        · exact Or.inl (subset_ground hA h)
        · exact Or.inr h
      · exact Or.inl (subset_ground hA hx)
    · rintro (hxU | hxY)
      · obtain ⟨A, hA, hxA⟩ := mem_ground.1 hxU
        refine ⟨φ A, ⟨A, hA, rfl⟩, ?_⟩
        dsimp only [φ]; split_ifs
        · exact mem_union_left Y hxA
        · exact hxA
      · refine ⟨φ A₀, ⟨A₀, mem_insert_of_mem hA₀G, rfl⟩, ?_⟩
        simp [φ, ha₀A₀, hxY]
  have hF₁card : (ground F₁).card = 11 := by
    rw [hF₁gr, card_union_of_disjoint hdisj, hYcard]; omega
  obtain ⟨z, hz⟩ := h11 F₁ hF₁cl hF₁0 hF₁card
  have hcardEq : F₁.card = F₀.card := card_image_of_injOn hφ_inj
  by_cases hzY : z ∈ Y
  · refine ⟨a₀, ?_⟩
    have hfeq : freq F₁ z = freq F₀ a₀ := by
      unfold freq
      have hfilt : F₁.filter (z ∈ ·) = (F₀.filter (a₀ ∈ ·)).image φ := by
        ext X; simp only [F₁, mem_filter, mem_image]
        constructor
        · rintro ⟨⟨A, hA, rfl⟩, hzX⟩
          refine ⟨A, ⟨hA, ?_⟩, rfl⟩
          dsimp only [φ] at hzX
          by_contra hna
          simp only [hna, ↓reduceIte] at hzX
          exact disjoint_left.1 hdisj (subset_ground hA hzX) hzY
        · rintro ⟨A, ⟨hA, haA⟩, rfl⟩
          exact ⟨⟨A, hA, rfl⟩, by simp [φ, haA, hzY]⟩
      rw [hfilt, card_image_of_injOn (hφ_inj.mono (filter_subset _ _))]
    omega
  · refine ⟨z, ?_⟩
    have hfeq : freq F₁ z = freq F₀ z := by
      unfold freq
      have hfilt : F₁.filter (z ∈ ·) = (F₀.filter (z ∈ ·)).image φ := by
        ext X; simp only [F₁, mem_filter, mem_image]
        constructor
        · rintro ⟨⟨A, hA, rfl⟩, hzX⟩
          refine ⟨A, ⟨hA, ?_⟩, rfl⟩
          dsimp only [φ] at hzX
          split_ifs at hzX
          · rcases mem_union.1 hzX with h | h
            · exact h
            · exact absurd h hzY
          · exact hzX
        · rintro ⟨A, ⟨hA, hzA⟩, rfl⟩
          refine ⟨⟨A, hA, rfl⟩, ?_⟩
          dsimp only [φ]; split_ifs
          · exact mem_union_left Y hzA
          · exact hzA
      rw [hfilt, card_image_of_injOn (hφ_inj.mono (filter_subset _ _))]
    omega

/-! ### 5. Context structure `BM11Ctx` and weighted slice accounting -/

/-- A putative 11-element counterexample to Frankl's conjecture containing `∅`. -/
structure BM11Ctx where
  F : Finset (Finset ℕ)
  closed : UnionClosed F
  empty_mem : (∅ : Finset ℕ) ∈ F
  ground_card : (ground F).card = 11
  no_maj : ∀ x, 2 * freq F x < F.card

namespace BM11Ctx

theorem ground_mem (ctx : BM11Ctx) : ground ctx.F ∈ ctx.F :=
  ctx.closed.ground_mem ⟨∅, ctx.empty_mem⟩

theorem no_card_one (ctx : BM11Ctx) {A : Finset ℕ} (hA : A ∈ ctx.F) : A.card ≠ 1 := by
  intro hc
  obtain ⟨a, rfl⟩ := card_eq_one.1 hc
  have := exists_majority_of_card_one ctx.closed hA
  have := ctx.no_maj a
  omega

theorem no_card_two (ctx : BM11Ctx) {A : Finset ℕ} (hA : A ∈ ctx.F) : A.card ≠ 2 := by
  intro hc
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
  obtain ⟨x, -, hx⟩ := exists_majority_of_card_two ctx.closed hab hA
  have := ctx.no_maj x
  omega

theorem three_le_card (ctx : BM11Ctx) {A : Finset ℕ} (hA : A ∈ ctx.F) (hne : A ≠ ∅) :
    3 ≤ A.card := by
  have h1 := ctx.no_card_one hA
  have h2 := ctx.no_card_two hA
  have h0 : 0 < A.card := card_pos.2 (nonempty_iff_ne_empty.2 hne)
  omega

theorem no_three_triples_common (ctx : BM11Ctx) {a : ℕ} {A B C : Finset ℕ}
    (hA : A ∈ ctx.F) (hB : B ∈ ctx.F) (hC : C ∈ ctx.F)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hcA : A.card = 3) (hcB : B.card = 3) (hcC : C.card = 3)
    (haA : a ∈ A) (haB : a ∈ B) (haC : a ∈ C) : False := by
  obtain ⟨x, -, hx⟩ := exists_majority_of_three_triples_common_point ctx.closed
    hA hB hC hAB hAC hBC hcA hcB hcC haA haB haC
  have := ctx.no_maj x
  omega

theorem no_three_triples_in_five (ctx : BM11Ctx) {S A B C : Finset ℕ} (hS : S.card = 5)
    (hA : A ∈ ctx.F) (hB : B ∈ ctx.F) (hC : C ∈ ctx.F)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hCS : C ⊆ S)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hcA : A.card = 3) (hcB : B.card = 3) (hcC : C.card = 3) : False := by
  obtain ⟨x, -, hx⟩ := exists_majority_of_three_triples_in_five ctx.closed hS
    hA hB hC hAS hBS hCS hAB hAC hBC hcA hcB hcC
  have := ctx.no_maj x
  omega

/-- Weighted share of the `S`-hypercube slice with base `K` (`S ⊆ U = ground F`). -/
def sliceShare (ctx : BM11Ctx) (S : Finset ℕ) (w : ℕ → ℕ) (K : Finset ℕ) : ℤ :=
  (∑ X ∈ slice ctx.F S K, setShare S w X) +
    ((slice ctx.F S K).card : ℤ) * setShare (ground ctx.F \ S) w K

theorem sliceShare_eq_sum (ctx : BM11Ctx) {S : Finset ℕ} (hSU : S ⊆ ground ctx.F)
    (w : ℕ → ℕ) {K : Finset ℕ} (hK : K ⊆ ground ctx.F \ S) :
    ctx.sliceShare S w K =
      ∑ X ∈ slice ctx.F S K, (2 * ∑ a ∈ X, (w a : ℤ) + 2 * ∑ a ∈ K, (w a : ℤ) -
        ∑ a ∈ ground ctx.F, (w a : ℤ)) := by
  unfold sliceShare
  have hU : ∑ a ∈ ground ctx.F, (w a : ℤ) =
      ∑ a ∈ S, (w a : ℤ) + ∑ a ∈ ground ctx.F \ S, (w a : ℤ) := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hSU]
  have hconst : ((slice ctx.F S K).card : ℤ) * setShare (ground ctx.F \ S) w K =
      ∑ _X ∈ slice ctx.F S K, setShare (ground ctx.F \ S) w K := by
    rw [sum_const, nsmul_eq_mul]
  rw [hconst, ← sum_add_distrib]
  refine sum_congr rfl fun X hX => ?_
  have hXS : X ⊆ S := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
  simp only [setShare, inter_eq_left.2 hXS, inter_eq_left.2 hK, hU]
  ring

theorem empty_mem_bases (ctx : BM11Ctx) (S : Finset ℕ) :
    (∅ : Finset ℕ) ∈ ctx.F.image (· \ S) :=
  mem_image.2 ⟨∅, ctx.empty_mem, by simp⟩

theorem top_mem_bases (ctx : BM11Ctx) (S : Finset ℕ) :
    ground ctx.F \ S ∈ ctx.F.image (· \ S) :=
  mem_image.2 ⟨ground ctx.F, ctx.ground_mem, rfl⟩

theorem base_subset_sdiff (ctx : BM11Ctx) {S K : Finset ℕ} (hK : K ∈ ctx.F.image (· \ S)) :
    K ⊆ ground ctx.F \ S := by
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hK
  exact sdiff_subset_sdiff (subset_ground hA) subset_rfl

/-- If the sum of `ctx.sliceShare S w K` over all active bases `K ∈ F.image (· \ S)` is
nonnegative (for `S ⊆ ground F` and positive total weight), then `ctx` is contradictory. -/
theorem absurd_of_sliceShare_sum_nonneg (ctx : BM11Ctx) {S : Finset ℕ}
    (hSU : S ⊆ ground ctx.F) {w : ℕ → ℕ} (hw : 0 < ∑ a ∈ ground ctx.F, w a)
    (hsum : 0 ≤ ∑ K ∈ ctx.F.image (· \ S), ctx.sliceShare S w K) : False := by
  have htot : 0 ≤ ∑ A ∈ ctx.F, setShare (ground ctx.F) w A := by
    rw [sum_setShare_eq_sum_slices_weighted ctx.F hSU w]
    exact hsum
  obtain ⟨x, -, hx⟩ := exists_majority_of_sum_share_nonneg hw htot
  have := ctx.no_maj x
  omega

/-- Constant-outer weight function: `wS i` on `e i`, `wOut` on `U \ S`, `0` elsewhere. -/
noncomputable def mkWeight {m : ℕ} (e : Fin m → ℕ) (wS : Fin m → ℕ) (wOut : ℕ) (a : ℕ) : ℕ :=
  if h : ∃ i : Fin m, e i = a then wS (Classical.choose h) else wOut

theorem mkWeight_apply {m : ℕ} {e : Fin m → ℕ} (he : Function.Injective e)
    (wS : Fin m → ℕ) (wOut : ℕ) (i : Fin m) :
    mkWeight e wS wOut (e i) = wS i := by
  have hex : ∃ j : Fin m, e j = e i := ⟨i, rfl⟩
  simp only [mkWeight, hex, ↓reduceDIte]
  congr 1; exact he (Classical.choose_spec hex)

theorem mkWeight_outside {m : ℕ} {e : Fin m → ℕ} (wS : Fin m → ℕ) (wOut : ℕ)
    {a : ℕ} (ha : a ∉ univ.image e) :
    mkWeight e wS wOut a = wOut := by
  have hno : ¬ ∃ i : Fin m, e i = a := fun ⟨i, hi⟩ => ha (mem_image.2 ⟨i, mem_univ _, hi⟩)
  simp only [mkWeight, hno, ↓reduceDIte]

theorem sum_mkWeight_ground (ctx : BM11Ctx) {m : ℕ} {e : Fin m → ℕ}
    (he : Function.Injective e) (hSU : univ.image e ⊆ ground ctx.F)
    (wS : Fin m → ℕ) (wOut : ℕ) :
    ∑ a ∈ ground ctx.F, mkWeight e wS wOut a =
      (∑ i : Fin m, wS i) + (11 - m) * wOut := by
  set S := univ.image e
  have hScard : S.card = m := by rw [card_image_of_injective _ he, card_univ, Fintype.card_fin]
  rw [← union_sdiff_of_subset hSU, sum_union disjoint_sdiff]
  have h1 : ∑ a ∈ S, mkWeight e wS wOut a = ∑ i : Fin m, wS i := by
    rw [sum_image fun i _ j _ hij => he hij]
    exact sum_congr rfl fun i _ => mkWeight_apply he wS wOut i
  have h2 : ∑ a ∈ ground ctx.F \ S, mkWeight e wS wOut a = (11 - m) * wOut := by
    have hc : ∀ a ∈ ground ctx.F \ S, mkWeight e wS wOut a = wOut := fun a ha =>
      mkWeight_outside wS wOut (mem_sdiff.1 ha).2
    rw [sum_congr rfl hc, sum_const, smul_eq_mul, card_sdiff, inter_eq_left.2 hSU,
      ctx.ground_card, hScard]
  rw [h1, h2]

/-- Transfer `sliceShare` on `S = univ.image e` with `mkWeight e wS wOut` into a bitmask sum over
`codes = (slice ctx.F S K).image (fun X => encFin (pullFin e X))`. -/
theorem sliceShare_eq_codes_sum (ctx : BM11Ctx) {m : ℕ} {e : Fin m → ℕ}
    (he : Function.Injective e) (hSU : univ.image e ⊆ ground ctx.F)
    (wS : Fin m → ℕ) (wOut : ℕ) {K : Finset ℕ} (hK : K ⊆ ground ctx.F \ univ.image e)
    {wt : ℕ → ℕ} (hwt : ∀ s : Finset (Fin m), wt (encFin s) = ∑ i ∈ s, wS i) :
    ctx.sliceShare (univ.image e) (mkWeight e wS wOut) K =
      ∑ x ∈ (slice ctx.F (univ.image e) K).image (fun X => encFin (pullFin e X)),
        (2 * ((wt x : ℤ) + (K.card : ℤ) * (wOut : ℤ)) -
          ((∑ i : Fin m, wS i : ℕ) + (11 - m) * wOut : ℕ)) := by
  set S := univ.image e
  rw [ctx.sliceShare_eq_sum hSU (mkWeight e wS wOut) hK]
  have htot := ctx.sum_mkWeight_ground he hSU wS wOut
  have htotZ : ∑ a ∈ ground ctx.F, (mkWeight e wS wOut a : ℤ) =
      (((∑ i : Fin m, wS i) + (11 - m) * wOut : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, htot]
  have hKsum : ∑ a ∈ K, (mkWeight e wS wOut a : ℤ) = (K.card : ℤ) * (wOut : ℤ) := by
    have hc : ∀ a ∈ K, (mkWeight e wS wOut a : ℤ) = (wOut : ℤ) := fun a ha => by
      rw [mkWeight_outside wS wOut (mem_sdiff.1 (hK ha)).2]
    rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
  rw [sum_image]
  · refine sum_congr rfl fun X hX => ?_
    have hXS : X ⊆ S := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
    have hXsum : ∑ a ∈ X, (mkWeight e wS wOut a : ℤ) = (wt (encFin (pullFin e X)) : ℤ) := by
      have h1 := sum_weight_pullFin he wS (mkWeight e wS wOut) (mkWeight_apply he wS wOut) X
      rw [inter_eq_left.2 hXS] at h1
      rw [h1, hwt, Nat.cast_sum]
    rw [hXsum, hKsum, htotZ]; ring
  · intro X hX Y hY hXY
    exact pullFin_injOn (mem_powerset.1 (slice_subset_powerset ctx.F S K hX))
      (mem_powerset.1 (slice_subset_powerset ctx.F S K hY)) (encFin_inj hXY)

end BM11Ctx

end BM11

end FranklHeightSix
