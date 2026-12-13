import MathProofs.FranklTwelve.TripleChecks

/-!
# A four-set inside a five-set is necessary

Combine the three two-triple checks with Vaughan's theorem and the large-slice
bounds. This leaves a single configuration from Table I, row 30.
-/

namespace FranklHeightSix.VZ

open Finset Poonen

variable {F : Finset (Finset ℕ)} {h : ℕ}

private theorem triple_count (hc : Counterexample h F) {D : Finset (Finset ℕ)} {R : Finset ℕ}
    (hd : ∀ K ∈ D, K ∈ F ∧ K.card = 3 ∧ K ⊆ R) : 3 * D.card ≤ 2 * R.card := by
  calc
    _ = ∑ K ∈ D, K.card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun K hk => (hd K hk).2.1.symm
    _ = ∑ x ∈ R, (D.filter (x ∈ ·)).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun K hk => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hd K hk).2.2]
      simp
    _ ≤ ∑ _ ∈ R, 2 := by
      refine sum_le_sum fun x _ => le_trans (card_le_card ?_)
        (hc.card_triples_le_two vaughanThree x)
      intro K hk
      obtain ⟨hk, hx⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨(hd _ hk).1, (hd _ hk).2.1, hx⟩
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem excludeTriples (hc : Counterexample h F) (h12 : (ground F).card = 12)
    {r : Row} (v : r.Valid) {price : ℕ → ℤ} {loss : ℤ} (lb : Lower r price loss F)
    (mono : Monotone price) (p0 : 0 ≤ price 0) (hl : 0 ≤ loss)
    (margin : (((2 * (12 - r.m) / 3 : ℕ) : ℤ) * loss) <
      ∑ i ∈ range ((12 - r.m) + 1), price i)
    {e : Fin r.m → ℕ} (he : Function.Injective e) (hm : univ.image e ∈ F)
    (ht : encFin (univ : Finset (Fin r.m)) = 2 ^ r.m - 1)
    (hg : ∀ a ∈ r.gens, ∃ X ∈ F, X ⊆ univ.image e ∧ encFin (pullFin e X) = a) : False := by
  let S := univ.image e
  let R := ground F \ S
  let bases := F.image (· \ S)
  let gain := fun K : Finset ℕ => r.share K.card (r.codes e F K)
  have hr : R.card = 12 - r.m := by
    rw [show R = ground F \ S from rfl, card_sdiff, inter_eq_left.2 (subset_ground hm),
      h12, card_image_of_injective _ he, card_univ, Fintype.card_fin]
  have sub : ∀ K ∈ bases, K ⊆ R := by
    intro K hk
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hk
    exact sdiff_subset_sdiff (subset_ground ha) subset_rfl
  let bad := fun K : Finset ℕ => K.card = 3 ∧ K ∈ F
  have hb : (bases.filter bad).card ≤ 2 * (12 - r.m) / 3 := by
    rw [← hr, Nat.le_div_iff_mul_le (by decide : 0 < 3), mul_comm]
    apply triple_count hc
    intro K hk
    obtain ⟨hk, h3, hF⟩ := mem_filter.mp hk
    exact ⟨hF, h3, sub K hk⟩
  have low : ∀ K ∈ bases, ∀ i ≤ K.card, price i ≤ gain K + (if bad K then loss else 0) := by
    intro K hK i hi
    have c := Row.make_cube v he hc.closed hm ht hg hK
    apply (mono hi).trans
    rcases lb _ ((card_le_card (sub _ hK)).trans hr.le) _ c with h | ⟨h3, h0, h⟩
    · exact le_add_of_le_of_nonneg h (by split <;> simp [hl])
    have hdis : Disjoint K S := by
      obtain ⟨A, -, rfl⟩ := mem_image.mp hK
      exact disjoint_sdiff.symm
    obtain ⟨X, hx, hx0⟩ := mem_image.mp h0
    obtain ⟨hxs, hmem⟩ := (BM11.mem_slice_iff_union hdis).mp hx
    have hp : pullFin e X = ∅ := encFin_inj (by simpa [encFin] using hx0)
    have heq := (BM11.BM11Ctx.pullFin_eq_empty_iff hxs).mp hp
    have hbK : bad K := ⟨h3, by simpa [heq] using hmem⟩
    simp only [hbK, ite_true]
    exact h
  have hu := budget hc h12 S gain price bad loss low p0 (Row.sum_nonpos v hc h12 he hm)
  change ∑ i ∈ range (R.card + 1), price i ≤ ((bases.filter bad).card : ℤ) * loss at hu
  rw [hr] at hu
  exact margin.not_ge (hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hl))


private theorem join_left {A D : Finset ℕ} : (A ∩ D) ∪ (A \ D) = A := by
  ext x
  simp only [mem_union, mem_inter, mem_sdiff]
  tauto

private theorem join_right {A D : Finset ℕ} : (A ∩ D) ∪ (D \ A) = D := by
  rw [inter_comm, join_left]

private theorem noOne (hc : Counterexample h F) (h12 : (ground F).card = 12)
    (clear : Clear 5 F) {A D : Finset ℕ} (ha : A ∈ F) (hd : D ∈ F)
    (hA : A.card = 3) (hD : D.card = 3) (hu : (A ∪ D).card = 5) : False := by
  have hi : (A ∩ D).card = 1 := by have := card_union_add_card_inter A D; omega
  obtain ⟨p, -, hp⟩ := enumerate hi
  obtain ⟨q, -, hq⟩ := enumerate (show (A \ D).card = 2 by rw [card_sdiff, inter_comm]; omega)
  obtain ⟨u, -, hur⟩ := enumerate (show (D \ A).card = 2 by rw [card_sdiff]; omega)
  let e : Fin 5 → ℕ := ![p 0, q 0, q 1, u 0, u 1]
  let I : Finset (Fin 5) := {0}
  let J : Finset (Fin 5) := {1, 2}
  let L : Finset (Fin 5) := {3, 4}
  have hI : I.image e = A ∩ D := by
    rw [← hp, show (univ : Finset (Fin 1)) = {0} by decide]
    simp [I, e]
  have hJ : J.image e = A \ D := by
    rw [← hq, show (univ : Finset (Fin 2)) = {0, 1} by decide]
    simp [J, e]
  have hL : L.image e = D \ A := by
    rw [← hur, show (univ : Finset (Fin 2)) = {0, 1} by decide]
    simp [L, e]
  have hia : (I ∪ J).image e = A := by rw [image_union, hI, hJ, join_left]
  have hid : (I ∪ L).image e = D := by rw [image_union, hI, hL, join_right]
  have hs : univ.image e = A ∪ D := by
    rw [show univ = (I ∪ J) ∪ (I ∪ L) by decide, image_union, hia, hid]
  have he : Function.Injective e := by
    have hin := (card_image_iff.mp (show (univ.image e).card = univ.card by
      rw [hs, hu, card_univ, Fintype.card_fin]))
    exact fun i j h => hin (mem_univ i) (mem_univ j) h
  have hm : univ.image e ∈ F := hs.symm ▸ hc.closed _ ha _ hd
  refine excludeTriples hc h12 vOne (lowerOne hc clear) ?_ (by decide) (by decide) (by decide)
    he hm (by decide) ?_
  · intro i j hij
    unfold priceOne
    split_ifs <;> omega
  intro x hx
  change x ∈ [7, 25, 31] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact gen he (I ∪ J) (hia.symm ▸ ha) (by decide)
  · exact gen he (I ∪ L) (hid.symm ▸ hd) (by decide)
  · exact gen he univ hm (by decide)

private theorem noTwo (hc : Counterexample h F) (h12 : (ground F).card = 12)
    (clear : Clear 4 F) {A D : Finset ℕ} (ha : A ∈ F) (hd : D ∈ F)
    (hA : A.card = 3) (hD : D.card = 3) (hu : (A ∪ D).card = 4) : False := by
  have hi : (A ∩ D).card = 2 := by have := card_union_add_card_inter A D; omega
  obtain ⟨p, -, hp⟩ := enumerate hi
  obtain ⟨q, -, hq⟩ := enumerate (show (A \ D).card = 1 by rw [card_sdiff, inter_comm]; omega)
  obtain ⟨u, -, hur⟩ := enumerate (show (D \ A).card = 1 by rw [card_sdiff]; omega)
  let e : Fin 4 → ℕ := ![p 0, p 1, q 0, u 0]
  let I : Finset (Fin 4) := {0, 1}
  let J : Finset (Fin 4) := {2}
  let L : Finset (Fin 4) := {3}
  have hI : I.image e = A ∩ D := by
    rw [← hp, show (univ : Finset (Fin 2)) = {0, 1} by decide]
    simp [I, e]
  have hJ : J.image e = A \ D := by
    rw [← hq, show (univ : Finset (Fin 1)) = {0} by decide]
    simp [J, e]
  have hL : L.image e = D \ A := by
    rw [← hur, show (univ : Finset (Fin 1)) = {0} by decide]
    simp [L, e]
  have hia : (I ∪ J).image e = A := by rw [image_union, hI, hJ, join_left]
  have hid : (I ∪ L).image e = D := by rw [image_union, hI, hL, join_right]
  have hs : univ.image e = A ∪ D := by
    rw [show univ = (I ∪ J) ∪ (I ∪ L) by decide, image_union, hia, hid]
  have he : Function.Injective e := by
    have hin := (card_image_iff.mp (show (univ.image e).card = univ.card by
      rw [hs, hu, card_univ, Fintype.card_fin]))
    exact fun i j h => hin (mem_univ i) (mem_univ j) h
  have hm : univ.image e ∈ F := hs.symm ▸ hc.closed _ ha _ hd
  refine excludeTriples hc h12 vTwo (lowerTwo hc clear) ?_ (by decide) (by decide) (by decide)
    he hm (by decide) ?_
  · intro i j hij
    unfold priceTwo
    split_ifs <;> omega
  intro x hx
  change x ∈ [7, 11, 15] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact gen he (I ∪ J) (hia.symm ▸ ha) (by decide)
  · exact gen he (I ∪ L) (hid.symm ▸ hd) (by decide)
  · exact gen he univ hm (by decide)

private theorem noApart (hc : Counterexample h F) (h12 : (ground F).card = 12)
    (clear : Clear 6 F) {A D : Finset ℕ} (ha : A ∈ F) (hd : D ∈ F)
    (hA : A.card = 3) (hD : D.card = 3) (hu : (A ∪ D).card = 6) : False := by
  have hi : (A ∩ D).card = 0 := by have := card_union_add_card_inter A D; omega
  obtain ⟨p, -, hp⟩ := enumerate hi
  obtain ⟨q, -, hq⟩ := enumerate (show (A \ D).card = 3 by rw [card_sdiff, inter_comm]; omega)
  obtain ⟨u, -, hur⟩ := enumerate (show (D \ A).card = 3 by rw [card_sdiff]; omega)
  let e : Fin 6 → ℕ := ![q 0, q 1, q 2, u 0, u 1, u 2]
  let I : Finset (Fin 6) := ∅
  let J : Finset (Fin 6) := {0, 1, 2}
  let L : Finset (Fin 6) := {3, 4, 5}
  have hI : I.image e = A ∩ D := by
    rw [← hp, show (univ : Finset (Fin 0)) = ∅ by decide]
    simp [I, e]
  have hJ : J.image e = A \ D := by
    rw [← hq, show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    simp [J, e]
  have hL : L.image e = D \ A := by
    rw [← hur, show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    simp [L, e]
  have hia : (I ∪ J).image e = A := by rw [image_union, hI, hJ, join_left]
  have hid : (I ∪ L).image e = D := by rw [image_union, hI, hL, join_right]
  have hs : univ.image e = A ∪ D := by
    rw [show univ = (I ∪ J) ∪ (I ∪ L) by decide, image_union, hia, hid]
  have he : Function.Injective e := by
    have hin := (card_image_iff.mp (show (univ.image e).card = univ.card by
      rw [hs, hu, card_univ, Fintype.card_fin]))
    exact fun i j h => hin (mem_univ i) (mem_univ j) h
  have hm : univ.image e ∈ F := hs.symm ▸ hc.closed _ ha _ hd
  refine excludeTriples hc h12 vApart (lowerApart hc clear) ?_ (by decide) (by decide) (by decide)
    he hm (by decide) ?_
  · intro i j hij
    unfold priceApart
    split_ifs <;> omega
  intro x hx
  change x ∈ [7, 56, 63] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact gen he (I ∪ J) (hia.symm ▸ ha) (by decide)
  · exact gen he (I ∪ L) (hid.symm ▸ hd) (by decide)
  · exact gen he univ hm (by decide)

/-- Configuration 30 in Table I, omitting the empty set. -/
def NestedFourFive (F : Finset (Finset ℕ)) : Prop :=
  ∃ A ∈ F, ∃ D ∈ F, A.card = 4 ∧ D.card = 5 ∧ A ⊆ D

/-- Every possible counterexample on twelve points contains a four-set
and a five-set extending it. No assumption of minimality is required. -/
theorem nested (hc : Counterexample h F) (h12 : (ground F).card = 12) :
    NestedFourFive F := by
  by_contra hn
  have start : ∀ A ∈ F, ∀ D ∈ F, (A.card = 4 ∨ D.card = 4) → (A ∪ D).card = 5 → False := by
    intro A ha D hd h hu
    rcases h with h | h
    · exact hn ⟨_, ha, _, hc.closed _ ha _ hd, h, hu, subset_union_left⟩
    · exact hn ⟨_, hd, _, hc.closed _ ha _ hd, h, hu, subset_union_right⟩
  have c5 : Clear 5 F := by
    intro A ha D hd
    simp [clash]
    exact start A ha D hd
  have c4 : Clear 4 F := by
    intro A ha D hd
    simp [clash]
    exact ⟨start A ha D hd, noOne hc h12 c5 ha hd⟩
  have c6 : Clear 6 F := by
    intro A ha D hd
    simp [clash]
    refine ⟨start A ha D hd, ?_⟩
    intro hA hD
    exact ⟨noOne hc h12 c5 ha hd hA hD, noTwo hc h12 c4 ha hd hA hD⟩
  obtain ⟨A, ha, D, hd, hA, hD, hne⟩ := (obstruction hc h12).resolve_right hn
  have hu := card_union_add_card_inter A D
  have hl : 3 < (A ∪ D).card := by
    by_contra! h
    exact hne ((eq_of_subset_of_card_le subset_union_left
      (by omega : (A ∪ D).card ≤ A.card)).trans
        (eq_of_subset_of_card_le subset_union_right (by omega : (A ∪ D).card ≤ D.card)).symm)
  have hu' : (A ∪ D).card = 5 ∨ (A ∪ D).card = 4 ∨ (A ∪ D).card = 6 := by omega
  rcases hu' with h | h | h
  · exact noOne hc h12 c5 ha hd hA hD h
  · exact noTwo hc h12 c4 ha hd hA hD h
  · exact noApart hc h12 c6 ha hd hA hD h

end FranklHeightSix.VZ
