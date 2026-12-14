import MathProofs.FranklHeightSix.Published.FranklElevenCert

/-!
# Bošnjak–Marković (2008) Section 3, Part A: Lemmas 3.1–3.5

Proves Lemmas 3.1 through 3.5 of Bošnjak & Marković (2008, *The 11-element case of Frankl's
conjecture*, Electron. J. Combin. 15, #R88) for any putative 11-element counterexample `BM11Ctx`:
- Lemma 3.1 (`no_two_triples_inter_two`): no two 3-sets share 2 elements;
- Lemma 3.2 (`no_three_quads_in_five`): no three 4-sets lie in a 5-set;
- Lemma 3.3 (`no_three_quads_inter_three`): no three 4-sets share 3 elements;
- Lemma 3.4 (`no_two_quads_in_five`): no two 4-sets lie in a 5-set;
- Lemma 3.5 (`no_two_triples_inter`): no two 3-sets intersect.
-/

namespace FranklHeightSix

namespace BM11

open Finset Poonen VaughanCert BM11Cert

/-! ### 1. Shared slice, bitmask-code, and union-closure helpers -/

/-- Nonempty finite union of members of a union-closed family lies in the family. -/
theorem biUnion_id_mem {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    (hcl : UnionClosed F) (hGF : G ⊆ F) (hne : G.Nonempty) : G.biUnion id ∈ F := by
  induction G using Finset.induction_on with
  | empty => exact absurd hne (by simp)
  | insert A s _ ih =>
    by_cases hs : s.Nonempty
    · rw [biUnion_insert]
      exact hcl A (hGF (mem_insert_self A s)) (s.biUnion id)
        (ih (fun X hX => hGF (mem_insert_of_mem hX)) hs)
    · have hsE : s = ∅ := not_nonempty_iff_eq_empty.1 hs
      subst hsE
      simpa using hGF (mem_insert_self A ∅)

/-- Extend a subset `A ⊆ U` with `A.card ≤ k ≤ U.card` to a `k`-subset of `U`. -/
theorem exists_superset_card {α : Type*} [DecidableEq α] {A U : Finset α} {k : ℕ}
    (hAU : A ⊆ U) (hAk : A.card ≤ k) (hkU : k ≤ U.card) :
    ∃ T, A ⊆ T ∧ T ⊆ U ∧ T.card = k := by
  have hle : k - A.card ≤ (U \ A).card := by
    rw [card_sdiff, inter_eq_left.2 hAU]; omega
  obtain ⟨B, hBUA, hBc⟩ := exists_subset_card_eq hle
  refine ⟨A ∪ B, subset_union_left, union_subset hAU (hBUA.trans sdiff_subset), ?_⟩
  rw [card_union_of_disjoint (disjoint_sdiff.mono_right hBUA), hBc]; omega

/-- Partition cardinality of a finset by a decidable predicate. -/
theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [card_eq_sum_ones, card_eq_sum_ones, card_eq_sum_ones]
  exact sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))

/-- Sum of cardinalities of pairwise disjoint subsets of `S` is at most `S.card`. -/
theorem sum_card_le_of_pairwiseDisjoint {α : Type*} [DecidableEq α]
    {B : Finset (Finset α)} {S : Finset α}
    (hdisj : (B : Set (Finset α)).PairwiseDisjoint id) (hsub : ∀ X ∈ B, X ⊆ S) :
    ∑ X ∈ B, X.card ≤ S.card := by
  have h1 : (B.biUnion id).card = ∑ X ∈ B, X.card := card_biUnion hdisj
  rw [← h1]
  exact card_le_card (biUnion_subset.2 hsub)

/-- Characterization of `slice G S K` when `Disjoint K S`: `X ∈ slice G S K ↔ X ⊆ S ∧ X ∪ K ∈ G`. -/
theorem mem_slice_iff_union {α : Type*} [DecidableEq α] {G : Finset (Finset α)}
    {S K X : Finset α} (hK : Disjoint K S) :
    X ∈ slice G S K ↔ X ⊆ S ∧ X ∪ K ∈ G := by
  rw [mem_slice]
  constructor
  · rintro ⟨A, hAG, rfl, rfl⟩
    refine ⟨inter_subset_right, ?_⟩
    have hEq : (A ∩ S) ∪ (A \ S) = A := by ext a; simp; tauto
    rwa [hEq]
  · rintro ⟨hXS, hXKG⟩
    refine ⟨X ∪ K, hXKG, ?_, ?_⟩
    · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hXS, empty_union, sdiff_eq_left.2 hK]
    · rw [union_inter_distrib_right, inter_eq_left.2 hXS,
        disjoint_iff_inter_eq_empty.1 hK, union_empty]

/-- Extract all 15 pairwise inequalities from `({a, b, c, d, e, f} : Finset ℕ).card = 6`. -/
theorem pairwise_distinct6 {a b c d e f : ℕ}
    (h6 : ({a, b, c, d, e, f} : Finset ℕ).card = 6) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f := by
  have c1 : ({b, c, d, e, f} : Finset ℕ).card ≤ 5 := by
    have h1 := card_insert_le b {c, d, e, f}
    have h2 := card_insert_le c {d, e, f}
    have h3 := card_insert_le d {e, f}
    have h4 := card_insert_le e ({f} : Finset ℕ)
    simp at h4; omega
  have ha : a ∉ ({b, c, d, e, f} : Finset ℕ) := fun hm => by rw [insert_eq_of_mem hm] at h6; omega
  have h5 : ({b, c, d, e, f} : Finset ℕ).card = 5 := by rw [card_insert_of_notMem ha] at h6; omega
  have c2 : ({c, d, e, f} : Finset ℕ).card ≤ 4 := by
    have h2 := card_insert_le c {d, e, f}
    have h3 := card_insert_le d {e, f}
    have h4 := card_insert_le e ({f} : Finset ℕ)
    simp at h4; omega
  have hb : b ∉ ({c, d, e, f} : Finset ℕ) := fun hm => by rw [insert_eq_of_mem hm] at h5; omega
  have h4 : ({c, d, e, f} : Finset ℕ).card = 4 := by rw [card_insert_of_notMem hb] at h5; omega
  have c3 : ({d, e, f} : Finset ℕ).card ≤ 3 := by
    have h3 := card_insert_le d {e, f}
    have h4 := card_insert_le e ({f} : Finset ℕ)
    simp at h4; omega
  have hc : c ∉ ({d, e, f} : Finset ℕ) := fun hm => by rw [insert_eq_of_mem hm] at h4; omega
  have h3 : ({d, e, f} : Finset ℕ).card = 3 := by rw [card_insert_of_notMem hc] at h4; omega
  have hd : d ∉ ({e, f} : Finset ℕ) := fun hm => by
    rw [insert_eq_of_mem hm] at h3
    have h4 := card_insert_le e ({f} : Finset ℕ); simp at h4; omega
  have h2 : ({e, f} : Finset ℕ).card = 2 := by rw [card_insert_of_notMem hd] at h3; omega
  have hef : e ≠ f := fun h => by rw [h] at h2; simp at h2
  simp only [mem_insert, mem_singleton, not_or] at ha hb hc hd
  tauto

namespace BM11Ctx

theorem slice_top_mem (ctx : BM11Ctx) {S K : Finset ℕ} (hK : K ∈ ctx.F.image (· \ S))
    (hS : S ∈ ctx.F) : S ∈ slice ctx.F S K := by
  obtain ⟨X, hX⟩ := slice_nonempty hK
  have hXS : X ⊆ S := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
  have h := slice_closed_with ctx.closed hS subset_rfl hX
  rwa [union_eq_right.2 hXS] at h

/-- Bitmask codes of a slice on `S = univ.image e`. -/
def sliceCodes (ctx : BM11Ctx) {m : ℕ} (e : Fin m → ℕ) (K : Finset ℕ) : Finset ℕ :=
  (slice ctx.F (univ.image e) K).image (fun X => encFin (pullFin e X))

theorem sliceCodes_lt (ctx : BM11Ctx) {m : ℕ} (e : Fin m → ℕ) (K : Finset ℕ) :
    ∀ x ∈ ctx.sliceCodes e K, x < 2 ^ m := fun x hx => by
  obtain ⟨X, _, rfl⟩ := mem_image.1 hx
  exact encFin_lt _

theorem sliceCodes_nonempty (ctx : BM11Ctx) {m : ℕ} (e : Fin m → ℕ) {K : Finset ℕ}
    (hK : K ∈ ctx.F.image (· \ univ.image e)) : (ctx.sliceCodes e K).Nonempty :=
  (slice_nonempty hK).image _

theorem sliceCodes_unionClosed (ctx : BM11Ctx) {m : ℕ} (e : Fin m → ℕ) (K : Finset ℕ) :
    ∀ a ∈ ctx.sliceCodes e K, ∀ b ∈ ctx.sliceCodes e K, Nat.lor a b ∈ ctx.sliceCodes e K := by
  intro a ha b hb
  obtain ⟨X, hX, rfl⟩ := mem_image.1 ha
  obtain ⟨Y, hY, rfl⟩ := mem_image.1 hb
  refine mem_image.2 ⟨X ∪ Y, slice_unionClosed ctx.closed _ _ X hX Y hY, ?_⟩
  rw [pullFin_union, encFin_union]

theorem sliceCodes_closed_of_mem (ctx : BM11Ctx) {m : ℕ} (e : Fin m → ℕ) (K : Finset ℕ)
    {A : Finset ℕ} (hA : A ∈ ctx.F) (hAS : A ⊆ univ.image e) :
    ∀ x ∈ ctx.sliceCodes e K, Nat.lor x (encFin (pullFin e A)) ∈ ctx.sliceCodes e K := by
  intro x hx
  obtain ⟨X, hX, rfl⟩ := mem_image.1 hx
  refine mem_image.2 ⟨X ∪ A, slice_closed_with ctx.closed hA hAS hX, ?_⟩
  rw [pullFin_union, encFin_union]

theorem encFin_pullFin_image {m : ℕ} {e : Fin m → ℕ} (he : Function.Injective e)
    (s : Finset (Fin m)) : encFin (pullFin e (s.image e)) = encFin s := by
  congr 1; ext i
  simp only [pullFin, mem_filter, mem_univ, true_and, mem_image]
  exact ⟨fun ⟨j, hj, hje⟩ => he hje ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

theorem pullFin_eq_empty_iff {m : ℕ} {e : Fin m → ℕ} {X : Finset ℕ} (hX : X ⊆ univ.image e) :
    pullFin e X = ∅ ↔ X = ∅ := by
  constructor
  · intro h; ext a
    simp only [notMem_empty, iff_false]
    intro ha
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hX ha)
    have : i ∈ pullFin e X := mem_filter.2 ⟨mem_univ i, ha⟩
    rw [h] at this; exact notMem_empty i this
  · rintro rfl; ext i; simp [pullFin]

theorem zero_mem_sliceCodes_iff (ctx : BM11Ctx) {m : ℕ} (e : Fin m → ℕ) {K : Finset ℕ}
    (hK : Disjoint K (univ.image e)) :
    0 ∈ ctx.sliceCodes e K ↔ K ∈ ctx.F := by
  simp only [sliceCodes, mem_image, mem_slice_iff_union hK]
  constructor
  · rintro ⟨X, ⟨hXS, hXK⟩, hx0⟩
    have hpe : pullFin e X = ∅ := encFin_inj (by simpa [encFin] using hx0)
    have hXe : X = ∅ := (pullFin_eq_empty_iff hXS).1 hpe
    simpa [hXe] using hXK
  · intro hKF
    exact ⟨∅, ⟨empty_subset _, by simpa using hKF⟩, by simp [pullFin, encFin]⟩

theorem pow2_mem_sliceCodes_iff (ctx : BM11Ctx) {m : ℕ} {e : Fin m → ℕ}
    (he : Function.Injective e) {K : Finset ℕ} (hK : Disjoint K (univ.image e)) (i : Fin m) :
    2 ^ i.val ∈ ctx.sliceCodes e K ↔ insert (e i) K ∈ ctx.F := by
  simp only [sliceCodes, mem_image, mem_slice_iff_union hK]
  constructor
  · rintro ⟨X, ⟨hXS, hXK⟩, hxi⟩
    have hpe : pullFin e X = {i} := encFin_inj (by simpa [encFin] using hxi)
    have hXe : X = {e i} := by
      ext a; simp only [mem_singleton]
      constructor
      · intro ha
        obtain ⟨j, -, rfl⟩ := mem_image.1 (hXS ha)
        have hj : j ∈ pullFin e X := mem_filter.2 ⟨mem_univ j, ha⟩
        rw [hpe, mem_singleton] at hj; rw [hj]
      · rintro rfl
        have hi : i ∈ pullFin e X := hpe ▸ mem_singleton_self i
        exact (mem_filter.1 hi).2
    simpa [hXe] using hXK
  · intro hKF
    refine ⟨{e i}, ⟨singleton_subset_iff.2 (mem_image.2 ⟨i, mem_univ i, rfl⟩),
      by simpa using hKF⟩, ?_⟩
    have hpe : pullFin e {e i} = {i} := by
      ext j; simp only [pullFin, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => he h, fun h => h ▸ rfl⟩
    simp [hpe, encFin]

theorem card_pow2_filter_sliceCodes (ctx : BM11Ctx) {m : ℕ} {e : Fin m → ℕ}
    (he : Function.Injective e) {K : Finset ℕ} (hK : Disjoint K (univ.image e)) :
    ((univ.image (fun i : Fin m => 2 ^ i.val)).filter (· ∈ ctx.sliceCodes e K)).card =
      (univ.filter (fun i : Fin m => insert (e i) K ∈ ctx.F)).card := by
  have hbij : (univ.image (fun i : Fin m => 2 ^ i.val)).filter (· ∈ ctx.sliceCodes e K) =
      (univ.filter (fun i : Fin m => insert (e i) K ∈ ctx.F)).image (fun i : Fin m => 2 ^ i.val) :=
        by
    ext x; simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hx⟩
      exact ⟨i, (ctx.pow2_mem_sliceCodes_iff he hK i).1 hx, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, (ctx.pow2_mem_sliceCodes_iff he hK i).2 hi⟩
  rw [hbij, card_image_of_injOn]
  intro i _ j _ hij
  exact Fin.ext (Nat.pow_right_injective (by omega : 1 < 2) hij)

theorem card_triples_sub_le_four (ctx : BM11Ctx) {R : Finset ℕ} (hR : R.card ≤ 7) :
    (ctx.F.filter (fun K => K ⊆ R ∧ K.card = 3)).card ≤ 4 := by
  set G := ctx.F.filter (fun K => K ⊆ R ∧ K.card = 3)
  have hdeg : ∀ x ∈ R, (G.filter (x ∈ ·)).card ≤ 2 := by
    intro x _
    by_contra hgt
    obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq (by omega : 3 ≤ (G.filter (x ∈ ·)).card)
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.1 hTc
    have hA := mem_filter.1 (hTsub (by simp : A ∈ ({A, B, C} : Finset (Finset ℕ))))
    have hB := mem_filter.1 (hTsub (by simp : B ∈ ({A, B, C} : Finset (Finset ℕ))))
    have hC := mem_filter.1 (hTsub (by simp : C ∈ ({A, B, C} : Finset (Finset ℕ))))
    exact ctx.no_three_triples_common (mem_filter.1 hA.1).1 (mem_filter.1 hB.1).1
      (mem_filter.1 hC.1).1 hAB hAC hBC (mem_filter.1 hA.1).2.2 (mem_filter.1 hB.1).2.2
      (mem_filter.1 hC.1).2.2 hA.2 hB.2 hC.2
  have hlhs : 3 * G.card = ∑ K ∈ G, (R.filter (· ∈ K)).card := by
    have h1 : ∀ K ∈ G, (R.filter (· ∈ K)).card = 3 := fun K hK => by
      have hKR : K ⊆ R := (mem_filter.1 hK).2.1
      have hEq : R.filter (· ∈ K) = K := by
        ext a; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨hKR h, h⟩⟩
      rw [hEq, (mem_filter.1 hK).2.2]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]
  have hswap : ∑ K ∈ G, (R.filter (· ∈ K)).card = ∑ x ∈ R, (G.filter (x ∈ ·)).card := by
    simp only [card_filter]; exact Finset.sum_comm
  have hrhs : ∑ x ∈ R, (G.filter (x ∈ ·)).card ≤ 2 * R.card := by
    calc
      ∑ x ∈ R, (G.filter (x ∈ ·)).card ≤ ∑ _x ∈ R, 2 := sum_le_sum hdeg
      _ = 2 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

/-- Partition a sum of `sliceShare` over active bases into `∅`, `U \ S`, `G` (bad bases),
and remaining nonnegative bases. -/
theorem sum_bases_ge_of_partition (ctx : BM11Ctx) {S : Finset ℕ} (hSU : S ⊆ ground ctx.F)
    (hSlt : S.card < 11) (w : ℕ → ℕ) (G : Finset (Finset ℕ))
    (hGsub : ∀ K ∈ G, K ∈ ctx.F.image (· \ S) ∧ K ≠ ∅ ∧ K ≠ ground ctx.F \ S)
    {c0 cTop cBad : ℤ}
    (h0 : c0 ≤ ctx.sliceShare S w ∅)
    (hTop : cTop ≤ ctx.sliceShare S w (ground ctx.F \ S))
    (hBad : ∀ K ∈ G, cBad ≤ ctx.sliceShare S w K)
    (hRest : ∀ K ∈ ctx.F.image (· \ S),
      K ≠ ∅ → K ≠ ground ctx.F \ S → K ∉ G → 0 ≤ ctx.sliceShare S w K) :
    c0 + cTop + (G.card : ℤ) * cBad ≤ ∑ K ∈ ctx.F.image (· \ S), ctx.sliceShare S w K := by
  set B := ctx.F.image (· \ S)
  set T := ground ctx.F \ S
  have h0neT : (∅ : Finset ℕ) ≠ T := fun heq => by
    have hTc : T.card = 11 - S.card := by rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card]
    rw [← heq, card_empty] at hTc; omega
  have h0nG : (∅ : Finset ℕ) ∉ G := fun h => (hGsub ∅ h).2.1 rfl
  have hTnG : T ∉ G := fun h => (hGsub T h).2.2 rfl
  set M := insert ∅ (insert T G)
  have hMsub : M ⊆ B := insert_subset (ctx.empty_mem_bases S)
    (insert_subset (ctx.top_mem_bases S) fun K hK => (hGsub K hK).1)
  rw [← union_sdiff_of_subset hMsub, sum_union disjoint_sdiff]
  have hRestSum : 0 ≤ ∑ K ∈ B \ M, ctx.sliceShare S w K := sum_nonneg fun K hK => by
    obtain ⟨hKB, hKnM⟩ := mem_sdiff.1 hK
    exact hRest K hKB (fun h => hKnM (h ▸ mem_insert_self ..))
      (fun h => hKnM (h ▸ mem_insert_of_mem (mem_insert_self ..)))
      (fun h => hKnM (mem_insert_of_mem (mem_insert_of_mem h)))
  have hMsum : ∑ K ∈ M, ctx.sliceShare S w K =
      ctx.sliceShare S w ∅ + ctx.sliceShare S w T + ∑ K ∈ G, ctx.sliceShare S w K := by
    rw [sum_insert (by simp [h0neT, h0nG]), sum_insert hTnG, add_assoc]
  have hGsum : (G.card : ℤ) * cBad ≤ ∑ K ∈ G, ctx.sliceShare S w K := by
    calc
      (G.card : ℤ) * cBad = ∑ _K ∈ G, cBad := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ K ∈ G, ctx.sliceShare S w K := sum_le_sum hBad
  linarith

/-- Same partition as `sum_bases_ge_of_partition`, pulling out one extra good base `W`. -/
theorem sum_bases_ge_of_partition_extra (ctx : BM11Ctx) {S : Finset ℕ} (hSU : S ⊆ ground ctx.F)
    (hSlt : S.card < 11) (w : ℕ → ℕ) (G : Finset (Finset ℕ))
    (hGsub : ∀ K ∈ G, K ∈ ctx.F.image (· \ S) ∧ K ≠ ∅ ∧ K ≠ ground ctx.F \ S)
    {W : Finset ℕ} (hWB : W ∈ ctx.F.image (· \ S))
    (hW0 : W ≠ ∅) (hWT : W ≠ ground ctx.F \ S) (hWnG : W ∉ G)
    {c0 cTop cW cBad : ℤ}
    (h0 : c0 ≤ ctx.sliceShare S w ∅)
    (hTop : cTop ≤ ctx.sliceShare S w (ground ctx.F \ S))
    (hW : cW ≤ ctx.sliceShare S w W)
    (hBad : ∀ K ∈ G, cBad ≤ ctx.sliceShare S w K)
    (hRest : ∀ K ∈ ctx.F.image (· \ S),
      K ≠ ∅ → K ≠ ground ctx.F \ S → K ∉ G → 0 ≤ ctx.sliceShare S w K) :
    c0 + cTop + cW + (G.card : ℤ) * cBad ≤ ∑ K ∈ ctx.F.image (· \ S), ctx.sliceShare S w K := by
  set B := ctx.F.image (· \ S)
  set T := ground ctx.F \ S
  have h0neT : (∅ : Finset ℕ) ≠ T := fun heq => by
    have hTc : T.card = 11 - S.card := by rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card]
    rw [← heq, card_empty] at hTc; omega
  have h0nG : (∅ : Finset ℕ) ∉ G := fun h => (hGsub ∅ h).2.1 rfl
  have hTnG : T ∉ G := fun h => (hGsub T h).2.2 rfl
  set M := insert ∅ (insert T (insert W G))
  have hMsub : M ⊆ B := insert_subset (ctx.empty_mem_bases S)
    (insert_subset (ctx.top_mem_bases S) (insert_subset hWB fun K hK => (hGsub K hK).1))
  rw [← union_sdiff_of_subset hMsub, sum_union disjoint_sdiff]
  have hRestSum : 0 ≤ ∑ K ∈ B \ M, ctx.sliceShare S w K := sum_nonneg fun K hK => by
    obtain ⟨hKB, hKnM⟩ := mem_sdiff.1 hK
    exact hRest K hKB (fun h => hKnM (h ▸ mem_insert_self ..))
      (fun h => hKnM (h ▸ mem_insert_of_mem (mem_insert_self ..)))
      (fun h => hKnM (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))))
  have hMsum : ∑ K ∈ M, ctx.sliceShare S w K =
      ctx.sliceShare S w ∅ + ctx.sliceShare S w T + ctx.sliceShare S w W +
        ∑ K ∈ G, ctx.sliceShare S w K := by
    rw [sum_insert (by simp [h0neT, hW0.symm, h0nG]),
      sum_insert (by simp [hWT.symm, hTnG]), sum_insert hWnG]; ring
  have hGsum : (G.card : ℤ) * cBad ≤ ∑ K ∈ G, ctx.sliceShare S w K := by
    calc
      (G.card : ℤ) * cBad = ∑ _K ∈ G, cBad := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ K ∈ G, ctx.sliceShare S w K := sum_le_sum hBad
  linarith

/-! ### 2. Lemma 3.1: no two 3-sets share 2 elements -/

/-- Helper for Lemma 3.1: among 3 distinct 3-subsets of a 7-set in `ctx.F`, some pair has union of
cardinality 5 or 6. -/
private theorem exists_union_five_or_six (ctx : BM11Ctx) {R : Finset ℕ} (hR : R.card = 7)
    {X Y Z : Finset ℕ} (hXF : X ∈ ctx.F) (hYF : Y ∈ ctx.F) (hZF : Z ∈ ctx.F)
    (hXR : X ⊆ R) (hYR : Y ⊆ R) (hZR : Z ⊆ R)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hcX : X.card = 3) (hcY : Y.card = 3) (hcZ : Z.card = 3) :
    ∃ W ∈ ctx.F, W ⊆ R ∧ (W.card = 5 ∨ W.card = 6) := by
  by_cases h1 : 5 ≤ (X ∪ Y).card
  · exact ⟨X ∪ Y, ctx.closed X hXF Y hYF, union_subset hXR hYR, by have := card_union_le X Y; omega⟩
  · by_cases h2 : 5 ≤ (X ∪ Z).card
    · exact ⟨X ∪ Z, ctx.closed X hXF Z hZF, union_subset hXR hZR,
          by have := card_union_le X Z; omega⟩
    · exfalso
      have hYsub : (Y \ X).card ≤ 1 := by
        have := card_union_add_card_inter X Y
        have : (Y \ X).card = Y.card - (X ∩ Y).card := by rw [card_sdiff, inter_comm]
        omega
      have hZsub : (Z \ X).card ≤ 1 := by
        have := card_union_add_card_inter X Z
        have : (Z \ X).card = Z.card - (X ∩ Z).card := by rw [card_sdiff, inter_comm]
        omega
      have hXYZsub : X ∪ Y ∪ Z ⊆ X ∪ (Y \ X) ∪ (Z \ X) := fun a ha => by
        simp only [mem_union, mem_sdiff] at ha ⊢; tauto
      have hXYZc : (X ∪ Y ∪ Z).card ≤ 5 :=
        (card_le_card hXYZsub).trans ((card_union_le _ _).trans
          (by have := card_union_le X (Y \ X); omega))
      obtain ⟨T5, hTsub, _, hT5c⟩ := exists_superset_card (k := 5)
        (union_subset (union_subset hXR hYR) hZR) hXYZc (by omega)
      exact ctx.no_three_triples_in_five hT5c hXF hYF hZF
        ((subset_union_left.trans subset_union_left).trans hTsub)
        ((subset_union_right.trans subset_union_left).trans hTsub)
        (subset_union_right.trans hTsub) hXY hXZ hYZ hcX hcY hcZ

/-- **Bošnjak–Marković Lemma 3.1.** An 11-element counterexample contains no two 3-sets
intersecting in 2 elements. -/
theorem no_two_triples_inter_two (ctx : BM11Ctx) {A₁ A₂ : Finset ℕ}
    (hA₁ : A₁ ∈ ctx.F) (hA₂ : A₂ ∈ ctx.F) (hc₁ : A₁.card = 3) (hc₂ : A₂.card = 3)
    (hinter : (A₁ ∩ A₂).card = 2) : False := by
  obtain ⟨a, b, hab, hABeq⟩ := card_eq_two.1 hinter
  have haM : a ∈ A₁ ∩ A₂ := hABeq.symm ▸ (by simp : a ∈ ({a, b} : Finset ℕ))
  have hbM : b ∈ A₁ ∩ A₂ := hABeq.symm ▸ (by simp : b ∈ ({a, b} : Finset ℕ))
  have ha1 := (mem_inter.1 haM).1; have ha2 := (mem_inter.1 haM).2
  have hb1 := (mem_inter.1 hbM).1; have hb2 := (mem_inter.1 hbM).2
  obtain ⟨c, hc⟩ := card_eq_one.1
    (by rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hb1⟩), card_erase_of_mem ha1, hc₁] :
      ((A₁.erase a).erase b).card = 1)
  obtain ⟨d, hd⟩ := card_eq_one.1
    (by rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hb2⟩), card_erase_of_mem ha2, hc₂] :
      ((A₂.erase a).erase b).card = 1)
  have hcM : c ∈ (A₁.erase a).erase b := hc ▸ mem_singleton_self c
  have hdM : d ∈ (A₂.erase a).erase b := hd ▸ mem_singleton_self d
  have hcb : c ≠ b := (mem_erase.1 hcM).1
  have hca : c ≠ a := (mem_erase.1 (mem_erase.1 hcM).2).1
  have hc1 : c ∈ A₁ := (mem_erase.1 (mem_erase.1 hcM).2).2
  have hdb : d ≠ b := (mem_erase.1 hdM).1
  have hda : d ≠ a := (mem_erase.1 (mem_erase.1 hdM).2).1
  have hd2 : d ∈ A₂ := (mem_erase.1 (mem_erase.1 hdM).2).2
  have hA1eq : A₁ = {a, b, c} := by
    have h1 : insert b ((A₁.erase a).erase b) = A₁.erase a :=
      insert_erase (mem_erase.2 ⟨hab.symm, hb1⟩)
    rw [← insert_erase ha1, ← h1, hc]
  have hA2eq : A₂ = {a, b, d} := by
    have h1 : insert b ((A₂.erase a).erase b) = A₂.erase a :=
      insert_erase (mem_erase.2 ⟨hab.symm, hb2⟩)
    rw [← insert_erase ha2, ← h1, hd]
  have hcd : c ≠ d := fun h => by
    have hc2 : c ∈ A₂ := h ▸ hd2
    have h3 : ({a, b, c} : Finset ℕ) ⊆ A₁ ∩ A₂ := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact mem_inter.2 ⟨by assumption, by assumption⟩
    have : 3 ≤ (A₁ ∩ A₂).card := (by rw [← hA1eq, hc₁] : 3 ≤ ({a, b, c} : Finset ℕ).card).trans
      (card_le_card h3)
    omega
  let e : Fin 4 → ℕ := ![a, b, c, d]
  have he : Function.Injective e := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  set S : Finset ℕ := univ.image e
  have hScard : S.card = 4 := by rw [card_image_of_injective _ he, card_univ, Fintype.card_fin]
  have hA1S : A₁ ⊆ S := by
    rw [hA1eq]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_image.2 ⟨0, mem_univ _, rfl⟩
    · exact mem_image.2 ⟨1, mem_univ _, rfl⟩
    · exact mem_image.2 ⟨2, mem_univ _, rfl⟩
  have hA2S : A₂ ⊆ S := by
    rw [hA2eq]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_image.2 ⟨0, mem_univ _, rfl⟩
    · exact mem_image.2 ⟨1, mem_univ _, rfl⟩
    · exact mem_image.2 ⟨3, mem_univ _, rfl⟩
  have hSU : S ⊆ ground ctx.F := fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    fin_cases i <;> dsimp [e]
    · exact subset_ground hA₁ ha1
    · exact subset_ground hA₁ hb1
    · exact subset_ground hA₁ hc1
    · exact subset_ground hA₂ hd2
  have hUScard : (ground ctx.F \ S).card = 7 := by
    rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card, hScard]
  let wS : Fin 4 → ℕ := ![8, 8, 6, 6]
  let w := mkWeight e wS 1
  have hwt : ∀ s : Finset (Fin 4), wt4 8 8 6 6 (encFin s) = ∑ i ∈ s, wS i :=
    Vaughan.sum_fin_eq_wt4 8 8 6 6
  have htotW : (∑ i : Fin 4, wS i) + (11 - 4) * 1 = 35 := by decide
  have hwt_pos : 0 < ∑ x ∈ ground ctx.F, w x := by
    rw [ctx.sum_mkWeight_ground he hSU wS 1, htotW]; omega
  have hcode1 : encFin (pullFin e A₁) = 7 := by
    have : A₁ = ({0, 1, 2} : Finset (Fin 4)).image e := by rw [hA1eq]; ext x; simp [e]
    rw [this, encFin_pullFin_image he]; decide
  have hcode2 : encFin (pullFin e A₂) = 11 := by
    have : A₂ = ({0, 1, 3} : Finset (Fin 4)).image e := by rw [hA2eq]; ext x; simp [e]
    rw [this, encFin_pullFin_image he]; decide
  have hcl7 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 7 ∈ ctx.sliceCodes e K := fun K =>
    hcode1 ▸ ctx.sliceCodes_closed_of_mem e K hA₁ hA1S
  have hcl11 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 11 ∈ ctx.sliceCodes e K := fun K =>
    hcode2 ▸ ctx.sliceCodes_closed_of_mem e K hA₂ hA2S
  have hshare : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        ∑ x ∈ ctx.sliceCodes e K, ((wt2_l31 x : ℤ) - (35 - 2 * (K.card : ℤ))) := by
    intro K hK
    rw [ctx.sliceShare_eq_codes_sum he hSU wS 1 hK hwt, htotW]
    refine sum_congr rfl fun x _ => ?_
    unfold wt2_l31; push_cast; ring
  have hk0 : 4 ≤ ctx.sliceShare S w ∅ := by
    rw [hshare (empty_subset _)]
    have h0m : 0 ∈ ctx.sliceCodes e ∅ :=
      (ctx.zero_mem_sliceCodes_iff e (disjoint_empty_left S)).2 ctx.empty_mem
    have h7m : 7 ∈ ctx.sliceCodes e ∅ := by simpa using hcl7 ∅ 0 h0m
    have h11m : 11 ∈ ctx.sliceCodes e ∅ := by simpa using hcl11 ∅ 0 h0m
    have h15m : 15 ∈ ctx.sliceCodes e ∅ := by simpa using hcl11 ∅ 7 h7m
    have hsub : ({0, 7, 11, 15} : Finset ℕ) ⊆ ctx.sliceCodes e ∅ := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    rw [← union_sdiff_of_subset hsub, sum_union disjoint_sdiff]
    have hcore : ∑ x ∈ ({0, 7, 11, 15} : Finset ℕ),
        ((wt2_l31 x : ℤ) - (35 - 2 * ((∅ : Finset ℕ).card : ℤ))) = 4 := by decide
    have hrest : 0 ≤ ∑ x ∈ ctx.sliceCodes e ∅ \ {0, 7, 11, 15},
        ((wt2_l31 x : ℤ) - (35 - 2 * ((∅ : Finset ℕ).card : ℤ))) := by
      refine sum_nonneg fun x hx => ?_
      obtain ⟨hxC, hxn⟩ := mem_sdiff.1 hx
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hxC
      obtain ⟨hXS, hXF0⟩ := (mem_slice_iff_union (disjoint_empty_left S)).1 hX
      have hX3 : 3 ≤ X.card := ctx.three_le_card (by simpa using hXF0)
        (fun hXe => hxn (by simp [hXe, pullFin, encFin]))
      have hp3 : 3 ≤ (pullFin e X).card := by
        have hEq : (pullFin e X).image e = X := by
          ext y; simp only [mem_image, pullFin, mem_filter, mem_univ, true_and]
          refine ⟨fun ⟨i, hi, hiy⟩ => hiy ▸ hi, fun hy => ?_⟩
          obtain ⟨i, -, hi⟩ := mem_image.1 (hXS hy); exact ⟨i, hi ▸ hy, hi⟩
        rw [← card_image_of_injective (pullFin e X) he, hEq]; exact hX3
      have hwt20 : 20 ≤ wt4 8 8 6 6 (encFin (pullFin e X)) := by
        rw [hwt]
        have hcomp : ∑ i ∈ (pullFin e X), wS i + ∑ i ∈ univ \ pullFin e X, wS i = 28 := by
          rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]; decide
        have hrem1 : (univ \ pullFin e X).card ≤ 1 := by
          rw [card_sdiff, inter_eq_left.2 (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hremle : ∑ i ∈ univ \ pullFin e X, wS i ≤ 8 := by
          calc
            ∑ i ∈ univ \ pullFin e X, wS i ≤ ∑ _i ∈ univ \ pullFin e X, 8 :=
              sum_le_sum fun i _ => by fin_cases i <;> decide
            _ = (univ \ pullFin e X).card * 8 := by rw [sum_const, smul_eq_mul]
            _ ≤ 8 := by omega
        omega
      simp only [wt2_l31, card_empty, Nat.cast_zero, mul_zero, sub_zero]; omega
    linarith
  have hk_ge : ∀ K ∈ ctx.F.image (· \ S),
      (K.card = 1 ∨ K.card = 2 ∨ K.card = 4 → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 3 → K ∉ ctx.F → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 3 → K ∈ ctx.F → -16 ≤ ctx.sliceShare S w K) ∧
      (K.card = 5 → K ∉ ctx.F → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 5 → K ∈ ctx.F → 17 ≤ ctx.sliceShare S w K) ∧
      (K.card = 6 → K ∉ ctx.F → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 6 → K ∈ ctx.F → 31 ≤ ctx.sliceShare S w K) ∧
      (K.card = 7 → K ∉ ctx.F → 35 ≤ ctx.sliceShare S w K) ∧
      (K.card = 7 → K ∈ ctx.F → 45 ≤ ctx.sliceShare S w K) := by
    intro K hKB
    have hKsub : K ⊆ ground ctx.F \ S := ctx.base_subset_sdiff hKB
    have hKdS : Disjoint K S := disjoint_sdiff.symm.mono_left hKsub
    have hBlt := ctx.sliceCodes_lt e K
    have hBne := ctx.sliceCodes_nonempty e hKB
    have hBuc := ctx.sliceCodes_unionClosed e K
    have h7K := hcl7 K; have h11K := hcl11 K
    have hKdisj : ∀ i : Fin 4, e i ∉ K := fun i hi =>
      (mem_sdiff.1 (hKsub hi)).2 (mem_image.2 ⟨i, mem_univ i, rfl⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (hc | hc | hc)
      · rw [hshare hKsub, hc, show (35 : ℤ) - 2 * ((1 : ℕ) : ℤ) = 33 by norm_num]
        refine l31_k1 hBlt hBne hBuc h7K h11K fun y hy hyB => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact ctx.no_card_one ((ctx.zero_mem_sliceCodes_iff e hKdS).1 hyB) hc
        · exact ctx.no_card_two ((ctx.pow2_mem_sliceCodes_iff he hKdS 0).1 (by simpa using hyB))
            (by rw [card_insert_of_notMem (hKdisj 0), hc])
        · exact ctx.no_card_two ((ctx.pow2_mem_sliceCodes_iff he hKdS 1).1 (by simpa using hyB))
            (by rw [card_insert_of_notMem (hKdisj 1), hc])
        · exact ctx.no_card_two ((ctx.pow2_mem_sliceCodes_iff he hKdS 2).1 (by simpa using hyB))
            (by rw [card_insert_of_notMem (hKdisj 2), hc])
        · exact ctx.no_card_two ((ctx.pow2_mem_sliceCodes_iff he hKdS 3).1 (by simpa using hyB))
            (by rw [card_insert_of_notMem (hKdisj 3), hc])
      · rw [hshare hKsub, hc, show (35 : ℤ) - 2 * ((2 : ℕ) : ℤ) = 31 by norm_num]
        refine l31_k2 hBlt hBne hBuc h7K h11K
          (fun h0 => ctx.no_card_two ((ctx.zero_mem_sliceCodes_iff e hKdS).1 h0) hc) ?_
        have hset : ({1, 2, 4, 8} : Finset ℕ) = univ.image (fun i : Fin 4 => 2 ^ i.val) := by decide
        rw [hset, ctx.card_pow2_filter_sliceCodes he hKdS]
        by_contra hgt
        obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq
          (by omega : 3 ≤ (univ.filter (fun i : Fin 4 => insert (e i) K ∈ ctx.F)).card)
        obtain ⟨i1, i2, i3, h12, h13, h23, rfl⟩ := card_eq_three.1 hTc
        obtain ⟨u, huK⟩ := card_pos.1 (by omega : 0 < K.card)
        have hf1 : insert (e i1) K ∈ ctx.F :=
          (mem_filter.1 (hTsub (by simp : i1 ∈ ({i1, i2, i3} : Finset (Fin 4))))).2
        have hf2 : insert (e i2) K ∈ ctx.F :=
          (mem_filter.1 (hTsub (by simp : i2 ∈ ({i1, i2, i3} : Finset (Fin 4))))).2
        have hf3 : insert (e i3) K ∈ ctx.F :=
          (mem_filter.1 (hTsub (by simp : i3 ∈ ({i1, i2, i3} : Finset (Fin 4))))).2
        have hne : ∀ {i j : Fin 4}, i ≠ j → insert (e i) K ≠ insert (e j) K :=
          fun {i j} hij heq => by
          rcases mem_insert.1 (heq ▸ mem_insert_self (e i) K) with h | h
          · exact hij (he h)
          · exact hKdisj i h
        exact ctx.no_three_triples_common hf1 hf2 hf3 (hne h12) (hne h13) (hne h23)
          (by rw [card_insert_of_notMem (hKdisj i1), hc])
          (by rw [card_insert_of_notMem (hKdisj i2), hc])
          (by rw [card_insert_of_notMem (hKdisj i3), hc])
          (mem_insert_of_mem huK) (mem_insert_of_mem huK) (mem_insert_of_mem huK)
      · rw [hshare hKsub, hc, show (35 : ℤ) - 2 * ((4 : ℕ) : ℤ) = 27 by norm_num]
        exact l31_k4 hBlt hBne hBuc h7K h11K
    · intro hc hnF; rw [hshare hKsub, hc, show (35 : ℤ) - 2 * ((3 : ℕ) : ℤ) = 29 by norm_num]
      exact l31_k3_no0 hBlt hBne hBuc h7K h11K
        (fun h0 => hnF ((ctx.zero_mem_sliceCodes_iff e hKdS).1 h0))
    · intro hc hF; rw [hshare hKsub, hc, show (35 : ℤ) - 2 * ((3 : ℕ) : ℤ) = 29 by norm_num]
      exact l31_k3_in0 hBlt hBne hBuc h7K h11K ((ctx.zero_mem_sliceCodes_iff e hKdS).2 hF)
    · intro hc hnF; rw [hshare hKsub, hc, show (35 : ℤ) - 2 * ((5 : ℕ) : ℤ) = 25 by norm_num]
      exact l31_k5_no0 hBlt hBne hBuc h7K h11K
        (fun h0 => hnF ((ctx.zero_mem_sliceCodes_iff e hKdS).1 h0))
    · intro hc hF; rw [hshare hKsub, hc, show (35 : ℤ) - 2 * ((5 : ℕ) : ℤ) = 25 by norm_num]
      exact l31_k5_in0 hBlt hBne hBuc h7K h11K ((ctx.zero_mem_sliceCodes_iff e hKdS).2 hF)
    · intro hc hnF; rw [hshare hKsub, hc, show (35 : ℤ) - 2 * ((6 : ℕ) : ℤ) = 23 by norm_num]
      exact l31_k6_no0 hBlt hBne hBuc h7K h11K
        (fun h0 => hnF ((ctx.zero_mem_sliceCodes_iff e hKdS).1 h0))
    · intro hc hF; rw [hshare hKsub, hc, show (35 : ℤ) - 2 * ((6 : ℕ) : ℤ) = 23 by norm_num]
      exact l31_k6_in0 hBlt hBne hBuc h7K h11K ((ctx.zero_mem_sliceCodes_iff e hKdS).2 hF)
    · intro hc hnF; rw [hshare hKsub, hc, show (35 : ℤ) - 2 * ((7 : ℕ) : ℤ) = 21 by norm_num]
      exact l31_k7_no0 hBlt hBne hBuc h7K h11K
        (fun h0 => hnF ((ctx.zero_mem_sliceCodes_iff e hKdS).1 h0))
    · intro hc hF; rw [hshare hKsub, hc, show (35 : ℤ) - 2 * ((7 : ℕ) : ℤ) = 21 by norm_num]
      exact l31_k7_in0 hBlt hBne hBuc h7K h11K ((ctx.zero_mem_sliceCodes_iff e hKdS).2 hF)
  set U := ground ctx.F
  set G := ctx.F.filter (fun K => K ⊆ U \ S ∧ K.card = 3)
  have hGle4 : G.card ≤ 4 := ctx.card_triples_sub_le_four (by omega)
  have hGsub : ∀ K ∈ G, K ∈ ctx.F.image (· \ S) ∧ K ≠ ∅ ∧ K ≠ U \ S := fun K hK => by
    obtain ⟨hKF, hKsub, hKc⟩ := mem_filter.1 hK
    exact ⟨mem_image.2 ⟨K, hKF, sdiff_eq_left.2 (disjoint_sdiff.symm.mono_left hKsub)⟩,
      fun h => by rw [h] at hKc; simp at hKc, fun h => by rw [h, hUScard] at hKc; omega⟩
  have hnonbad : ∀ K ∈ ctx.F.image (· \ S), K ≠ ∅ → K ≠ U \ S → K ∉ G →
      0 ≤ ctx.sliceShare S w K := by
    intro K hKB hne0 hneT hnG
    have hKsub : K ⊆ U \ S := ctx.base_subset_sdiff hKB
    have hKpos : 0 < K.card := card_pos.2 (nonempty_iff_ne_empty.2 hne0)
    have hKlt : K.card < 7 := by
      have hle : K.card ≤ 7 := (card_le_card hKsub).trans hUScard.le
      by_contra hge; exact hneT (eq_of_subset_of_card_le hKsub (by omega))
    have hc := hk_ge K hKB
    rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 ∨ K.card = 5 ∨ K.card = 6
        by omega) with h | h | h | h | h | h
    · exact hc.1 (Or.inl h)
    · exact hc.1 (Or.inr (Or.inl h))
    · exact hc.2.1 h (fun hF => hnG (mem_filter.2 ⟨hF, hKsub, h⟩))
    · exact hc.1 (Or.inr (Or.inr h))
    · by_cases hF : K ∈ ctx.F
      · linarith [hc.2.2.2.2.1 h hF]
      · exact hc.2.2.2.1 h hF
    · by_cases hF : K ∈ ctx.F
      · linarith [hc.2.2.2.2.2.2.1 h hF]
      · exact hc.2.2.2.2.2.1 h hF
  have hBad : ∀ K ∈ G, -16 ≤ ctx.sliceShare S w K := fun K hK =>
    (hk_ge K (hGsub K hK).1).2.2.1 (mem_filter.1 hK).2.2 (mem_filter.1 hK).1
  have hTop35 : 35 ≤ ctx.sliceShare S w (U \ S) := by
    have hc := hk_ge (U \ S) (ctx.top_mem_bases S)
    by_cases hF : U \ S ∈ ctx.F
    · linarith [hc.2.2.2.2.2.2.2.2 hUScard hF]
    · exact hc.2.2.2.2.2.2.2.1 hUScard hF
  by_cases hG2 : G.card ≤ 2
  · have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w G hGsub hk0 hTop35 hBad hnonbad
    exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by omega)
  have hG3 : 3 ≤ G.card := by omega
  set UG := G.biUnion id
  have hUGF : UG ∈ ctx.F := biUnion_id_mem ctx.closed (fun K hK => (mem_filter.1 hK).1)
    (card_pos.1 (by omega))
  have hUGsub : UG ⊆ U \ S := biUnion_subset.2 fun K hK => (mem_filter.1 hK).2.1
  have hUG_ge6 : 6 ≤ UG.card := by
    by_contra hlt
    obtain ⟨T5, hUGT, _, hT5c⟩ := exists_superset_card (k := 5) hUGsub (by omega) (by omega)
    obtain ⟨H, hHG, hHc⟩ := exists_subset_card_eq hG3
    obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := card_eq_three.1 hHc
    have hXm := hHG (by simp : X ∈ ({X, Y, Z} : Finset (Finset ℕ)))
    have hYm := hHG (by simp : Y ∈ ({X, Y, Z} : Finset (Finset ℕ)))
    have hZm := hHG (by simp : Z ∈ ({X, Y, Z} : Finset (Finset ℕ)))
    have hX := mem_filter.1 hXm; have hY := mem_filter.1 hYm; have hZ := mem_filter.1 hZm
    exact ctx.no_three_triples_in_five hT5c hX.1 hY.1 hZ.1
      ((subset_biUnion_of_mem id hXm).trans hUGT)
      ((subset_biUnion_of_mem id hYm).trans hUGT)
      ((subset_biUnion_of_mem id hZm).trans hUGT) hXY hXZ hYZ hX.2.2 hY.2.2 hZ.2.2
  have hUGle7 : UG.card ≤ 7 := (card_le_card hUGsub).trans hUScard.le
  by_cases hUG6 : UG.card = 6
  · have hUGB : UG ∈ ctx.F.image (· \ S) := mem_image.2
      ⟨UG, hUGF, sdiff_eq_left.2 (disjoint_sdiff.symm.mono_left hUGsub)⟩
    have hUG31 : 31 ≤ ctx.sliceShare S w UG := (hk_ge UG hUGB).2.2.2.2.2.2.1 hUG6 hUGF
    have hsum := ctx.sum_bases_ge_of_partition_extra hSU (by omega) w G hGsub hUGB
      (fun h => by rw [h] at hUG6; simp at hUG6) (fun h => by rw [h, hUScard] at hUG6; omega)
      (fun h => by have := (mem_filter.1 h).2.2; omega) hk0 hTop35 hUG31 hBad hnonbad
    exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by omega)
  have hUGeq : UG = U \ S := eq_of_subset_of_card_le hUGsub (by omega)
  have hTop45 : 45 ≤ ctx.sliceShare S w (U \ S) :=
    (hk_ge (U \ S) (ctx.top_mem_bases S)).2.2.2.2.2.2.2.2 hUScard (hUGeq ▸ hUGF)
  by_cases hG3eq : G.card = 3
  · have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w G hGsub hk0 hTop45 hBad hnonbad
    exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by omega)
  obtain ⟨H, hHG, hHc⟩ := exists_subset_card_eq hG3
  obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := card_eq_three.1 hHc
  have hX := mem_filter.1 (hHG (by simp : X ∈ ({X, Y, Z} : Finset (Finset ℕ))))
  have hY := mem_filter.1 (hHG (by simp : Y ∈ ({X, Y, Z} : Finset (Finset ℕ))))
  have hZ := mem_filter.1 (hHG (by simp : Z ∈ ({X, Y, Z} : Finset (Finset ℕ))))
  obtain ⟨W, hWF, hWsub, hWc⟩ := ctx.exists_union_five_or_six hUScard
    hX.1 hY.1 hZ.1 hX.2.1 hY.2.1 hZ.2.1 hXY hXZ hYZ hX.2.2 hY.2.2 hZ.2.2
  have hWB : W ∈ ctx.F.image (· \ S) := mem_image.2
    ⟨W, hWF, sdiff_eq_left.2 (disjoint_sdiff.symm.mono_left hWsub)⟩
  have hW17 : 17 ≤ ctx.sliceShare S w W :=
    hWc.elim (fun hc => (hk_ge W hWB).2.2.2.2.1 hc hWF)
      (fun hc => by linarith [(hk_ge W hWB).2.2.2.2.2.2.1 hc hWF])
  have hsum := ctx.sum_bases_ge_of_partition_extra hSU (by omega) w G hGsub hWB
    (fun h => by rw [h] at hWc; simp at hWc) (fun h => by rw [h, hUScard] at hWc; omega)
    (fun h => by have := (mem_filter.1 h).2.2; omega) hk0 hTop45 hW17 hBad hnonbad
  exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by omega)

/-- Corollary of Lemma 3.1: any two distinct 3-sets in `ctx.F` share at most 1 element. -/
theorem card_inter_triples_le_one (ctx : BM11Ctx) {A B : Finset ℕ}
    (hA : A ∈ ctx.F) (hB : B ∈ ctx.F) (hAB : A ≠ B) (hcA : A.card = 3) (hcB : B.card = 3) :
    (A ∩ B).card ≤ 1 := by
  have hle : (A ∩ B).card ≤ 3 := (card_le_card inter_subset_left).trans hcA.le
  by_contra hgt
  rcases (show (A ∩ B).card = 2 ∨ (A ∩ B).card = 3 by omega) with h2 | h3
  · exact ctx.no_two_triples_inter_two hA hB hcA hcB h2
  · have hEq : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hAB (eq_of_subset_of_card_le (hEq ▸ inter_subset_right) (by omega))

/-- Corollary of Lemma 3.1: for `|K| = 1`, the 2-sets in `slice ctx.F S K` are pairwise disjoint. -/
theorem slice_two_pairwiseDisjoint_of_k1 (ctx : BM11Ctx) {S K : Finset ℕ}
    (hKdS : Disjoint K S) (hc : K.card = 1) :
    (((slice ctx.F S K).filter (·.card = 2)) : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro X hX Y hY hXY
  rw [Function.onFun, disjoint_iff_inter_eq_empty]
  by_contra hne; obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
  have hX' := mem_filter.1 hX; have hY' := mem_filter.1 hY
  obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX'.1
  obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 hY'.1
  have hdX : Disjoint X K := hKdS.symm.mono_left hXS
  have hdY : Disjoint Y K := hKdS.symm.mono_left hYS
  have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
    have := congrArg (· \ K) h
    simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
  obtain ⟨v, hvK⟩ := card_pos.1 (by omega : 0 < K.card)
  have huv : u ≠ v := fun h => disjoint_left.1 hdX (mem_inter.1 hu).1 (h ▸ hvK)
  have hge2 : 2 ≤ ((X ∪ K) ∩ (Y ∪ K)).card :=
    (by rw [card_pair huv] : 2 ≤ ({u, v} : Finset ℕ).card).trans (card_le_card fun t ht => by
      simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
      · exact mem_inter.2 ⟨mem_union_left _ (mem_inter.1 hu).1, mem_union_left _ (mem_inter.1 hu).2⟩
      · exact mem_inter.2 ⟨mem_union_right _ hvK, mem_union_right _ hvK⟩)
  exact absurd (ctx.card_inter_triples_le_one hXKF hYKF hneq
    (by rw [card_union_of_disjoint hdX, hX'.2, hc])
    (by rw [card_union_of_disjoint hdY, hY'.2, hc])) (by omega)

/-- Corollary of Lemma 3.1: for `|K| = 2`, `slice ctx.F S K` contains at most one singleton. -/
theorem slice_one_le_one_of_k2 (ctx : BM11Ctx) {S K : Finset ℕ}
    (hKdS : Disjoint K S) (hc : K.card = 2) :
    ((slice ctx.F S K).filter (·.card = 1)).card ≤ 1 := by
  by_contra hgt
  obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1 (by omega : 1 < ((slice ctx.F S K).filter
      (·.card = 1)).card)
  have hX' := mem_filter.1 hX; have hY' := mem_filter.1 hY
  obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX'.1
  obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 hY'.1
  have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
  have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
    have := congrArg (· \ K) h
    simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
  have hge2 : 2 ≤ ((X ∪ K) ∩ (Y ∪ K)).card :=
    hc ▸ card_le_card (subset_inter subset_union_right subset_union_right)
  exact absurd (ctx.card_inter_triples_le_one hXKF hYKF hneq
    (by rw [card_union_of_disjoint hdX, hX'.2, hc])
    (by rw [card_union_of_disjoint hdY, hY'.2, hc])) (by omega)

/-- Shared `k = 1` bound for uniform weight 4 on a 5-set `S ∈ ctx.F` (used in Lemmas 3.2, 3.4). -/
theorem uniform5_k1_nonneg (ctx : BM11Ctx) {S K : Finset ℕ} (hS : S.card = 5) (hSF : S ∈ ctx.F)
    (hKB : K ∈ ctx.F.image (· \ S)) (hKdS : Disjoint K S) (hc : K.card = 1) :
    0 ≤ ∑ X ∈ slice ctx.F S K, (4 * (X.card : ℤ) + (K.card : ℤ) - 13) := by
  set sl := slice ctx.F S K
  have hSmem : S ∈ sl := ctx.slice_top_mem hKB hSF
  rw [← insert_erase hSmem, sum_insert (notMem_erase S sl)]
  have hSval : 4 * (S.card : ℤ) + (K.card : ℤ) - 13 = 8 := by rw [hS, hc]; norm_num
  set B2 := (sl.erase S).filter (·.card = 2)
  have hB2le : B2.card ≤ 2 := by
    have hdisj : (B2 : Set (Finset ℕ)).PairwiseDisjoint id :=
      (ctx.slice_two_pairwiseDisjoint_of_k1 hKdS hc).subset fun X hX =>
        mem_filter.2 ⟨mem_of_mem_erase (mem_filter.1 hX).1, (mem_filter.1 hX).2⟩
    have hsum2 : ∑ X ∈ B2, X.card ≤ S.card := sum_card_le_of_pairwiseDisjoint hdisj fun X hX =>
      mem_powerset.1 (slice_subset_powerset ctx.F S K (mem_of_mem_erase (mem_filter.1 hX).1))
    have hl : ∑ X ∈ B2, X.card = 2 * B2.card := by
      rw [sum_congr rfl fun X hX => (mem_filter.1 hX).2, sum_const, smul_eq_mul, mul_comm]
    omega
  have hrest : -8 ≤ ∑ X ∈ sl.erase S, (4 * (X.card : ℤ) + (K.card : ℤ) - 13) := by
    rw [← sum_filter_add_sum_filter_not _ (·.card = 2)]
    have h4 : ∀ X ∈ B2, (4 * (X.card : ℤ) + (K.card : ℤ) - 13) = -4 := fun X hX => by
      rw [(mem_filter.1 hX).2, hc]; norm_num
    have h1 : ∑ X ∈ B2, (4 * (X.card : ℤ) + (K.card : ℤ) - 13) = -4 * (B2.card : ℤ) := by
      rw [sum_congr rfl h4, sum_const, nsmul_eq_mul]; ring
    have h2 : 0 ≤ ∑ X ∈ (sl.erase S).filter (fun X => ¬ X.card = 2),
        (4 * (X.card : ℤ) + (K.card : ℤ) - 13) := sum_nonneg fun X hX => by
      obtain ⟨hXe, hXc2⟩ := mem_filter.1 hX
      obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_of_mem_erase hXe)
      have hKne : X ∪ K ≠ ∅ := fun h => by
        have : K = ∅ := subset_empty.1 (h ▸ subset_union_right); rw [this] at hc; simp at hc
      have h3 := ctx.three_le_card hXKF hKne
      rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hc] at h3
      rw [hc]; omega
    linarith
  linarith

/-- Corollary of Lemma 3.1 + `no_three_triples_in_five`: if a 6-set `R` contains at least 3
distinct 3-sets in `ctx.F`, then `R ∈ ctx.F` and some 5-subset `W ⊆ R` lies in `ctx.F`. -/
theorem exists_five_and_top_of_three_triples_in_six (ctx : BM11Ctx) {R : Finset ℕ}
    (hR : R.card = 6) (G : Finset (Finset ℕ))
    (hG : ∀ K ∈ G, K ∈ ctx.F ∧ K ⊆ R ∧ K.card = 3) (hG3 : 3 ≤ G.card) :
    R ∈ ctx.F ∧ ∃ W ∈ ctx.F, W ⊆ R ∧ W.card = 5 := by
  obtain ⟨H, hHG, hHc⟩ := exists_subset_card_eq hG3
  obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := card_eq_three.1 hHc
  have hX := hG X (hHG (by simp : X ∈ ({X, Y, Z} : Finset (Finset ℕ))))
  have hY := hG Y (hHG (by simp : Y ∈ ({X, Y, Z} : Finset (Finset ℕ))))
  have hZ := hG Z (hHG (by simp : Z ∈ ({X, Y, Z} : Finset (Finset ℕ))))
  have hinter : ∃ A ∈ ({X, Y, Z} : Finset (Finset ℕ)),
      ∃ B ∈ ({X, Y, Z} : Finset (Finset ℕ)), A ≠ B ∧ (A ∩ B).Nonempty := by
    by_contra hno; push Not at hno
    have hdXY : Disjoint X Y := disjoint_iff_inter_eq_empty.2
      (hno X (by simp) Y (by simp) hXY)
    have hdXZ : Disjoint X Z := disjoint_iff_inter_eq_empty.2
      (hno X (by simp) Z (by simp) hXZ)
    have hdYZ : Disjoint Y Z := disjoint_iff_inter_eq_empty.2
      (hno Y (by simp) Z (by simp) hYZ)
    have h9 : (X ∪ Y ∪ Z).card = 9 := by
      rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hdXZ, hdYZ⟩),
        card_union_of_disjoint hdXY, hX.2.2, hY.2.2, hZ.2.2]
    have hle6 : (X ∪ Y ∪ Z).card ≤ 6 :=
      (card_le_card (union_subset (union_subset hX.2.1 hY.2.1) hZ.2.1)).trans hR.le
    omega
  obtain ⟨A, hAm, B, hBm, hAB, hABi⟩ := hinter
  have hA := hG A (hHG hAm); have hB := hG B (hHG hBm)
  have hi1 : (A ∩ B).card = 1 := by
    have := card_pos.2 hABi
    have := ctx.card_inter_triples_le_one hA.1 hB.1 hAB hA.2.2 hB.2.2; omega
  have hAB5 : (A ∪ B).card = 5 := by have := card_union_add_card_inter A B; omega
  have hABF : A ∪ B ∈ ctx.F := ctx.closed A hA.1 B hB.1
  have hABsub : A ∪ B ⊆ R := union_subset hA.2.1 hB.2.1
  have hexC : ∃ C ∈ ({X, Y, Z} : Finset (Finset ℕ)), C ≠ A ∧ C ≠ B := by
    have h1 : ({X, Y, Z} : Finset (Finset ℕ)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hXY, hXZ]), card_pair hYZ]
    have h2 : ({A, B} : Finset (Finset ℕ)).card = 2 := card_pair hAB
    have hsub : ({A, B} : Finset (Finset ℕ)) ⊆ {X, Y, Z} := fun t ht => by
      simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
    have hpos : 0 < (({X, Y, Z} : Finset (Finset ℕ)) \ {A, B}).card := by
      rw [card_sdiff, inter_eq_left.2 hsub, h1, h2]; omega
    obtain ⟨C, hC⟩ := card_pos.1 hpos
    obtain ⟨hCm, hCn⟩ := mem_sdiff.1 hC
    exact ⟨C, hCm, fun h => hCn (h ▸ by simp), fun h => hCn (h ▸ by simp)⟩
  obtain ⟨C, hCm, hCA, hCB⟩ := hexC
  have hC := hG C (hHG hCm)
  have hCnAB : ¬ C ⊆ A ∪ B := fun hsub =>
    ctx.no_three_triples_in_five hAB5 hA.1 hB.1 hC.1 subset_union_left subset_union_right hsub
      hAB hCA.symm hCB.symm hA.2.2 hB.2.2 hC.2.2
  have hReq : (A ∪ B) ∪ C = R := eq_of_subset_of_card_le (union_subset hABsub hC.2.1) (by
    have hlt : (A ∪ B).card < ((A ∪ B) ∪ C).card := card_lt_card
      (Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left,
          fun heq => hCnAB (heq ▸ subset_union_right)⟩)
    omega)
  exact ⟨hReq ▸ ctx.closed _ hABF _ hC.1, A ∪ B, hABF, hABsub, hAB5⟩

/-! ### 3. Lemma 3.2: no three 4-sets in a 5-set -/

/-- **Bošnjak–Marković Lemma 3.2.** An 11-element counterexample contains no three distinct
4-element subsets of a 5-element set. -/
theorem no_three_quads_in_five (ctx : BM11Ctx) {S A₁ A₂ A₃ : Finset ℕ} (hS : S.card = 5)
    (hA₁ : A₁ ∈ ctx.F) (hA₂ : A₂ ∈ ctx.F) (hA₃ : A₃ ∈ ctx.F)
    (hA₁S : A₁ ⊆ S) (hA₂S : A₂ ⊆ S) (hA₃S : A₃ ⊆ S)
    (hA12 : A₁ ≠ A₂) (hA13 : A₁ ≠ A₃) (hA23 : A₂ ≠ A₃)
    (hc₁ : A₁.card = 4) (hc₂ : A₂.card = 4) (hc₃ : A₃.card = 4) : False := by
  obtain ⟨e₀, he₀⟩ := card_eq_one.1 (by rw [card_sdiff, inter_eq_left.2 hA₁S, hS,
      hc₁] : (S \ A₁).card = 1)
  obtain ⟨d₀, hd₀⟩ := card_eq_one.1 (by rw [card_sdiff, inter_eq_left.2 hA₂S, hS,
      hc₂] : (S \ A₂).card = 1)
  obtain ⟨c₀, hc₀⟩ := card_eq_one.1 (by rw [card_sdiff, inter_eq_left.2 hA₃S, hS,
      hc₃] : (S \ A₃).card = 1)
  have heS : e₀ ∈ S := (mem_sdiff.1 (he₀ ▸ mem_singleton_self e₀)).1
  have hdS : d₀ ∈ S := (mem_sdiff.1 (hd₀ ▸ mem_singleton_self d₀)).1
  have hcS : c₀ ∈ S := (mem_sdiff.1 (hc₀ ▸ mem_singleton_self c₀)).1
  have hA1eq : A₁ = S.erase e₀ := by
    have := Finset.sdiff_sdiff_eq_self hA₁S; rw [he₀, sdiff_singleton_eq_erase] at this
    exact this.symm
  have hA2eq : A₂ = S.erase d₀ := by
    have := Finset.sdiff_sdiff_eq_self hA₂S; rw [hd₀, sdiff_singleton_eq_erase] at this
    exact this.symm
  have hA3eq : A₃ = S.erase c₀ := by
    have := Finset.sdiff_sdiff_eq_self hA₃S; rw [hc₀, sdiff_singleton_eq_erase] at this
    exact this.symm
  have hed : e₀ ≠ d₀ := fun h => hA12 (by rw [hA1eq, hA2eq, h])
  have hec : e₀ ≠ c₀ := fun h => hA13 (by rw [hA1eq, hA3eq, h])
  have hdc : d₀ ≠ c₀ := fun h => hA23 (by rw [hA2eq, hA3eq, h])
  have hremc : (S \ {c₀, d₀, e₀}).card = 2 := by
    have hsub : ({c₀, d₀, e₀} : Finset ℕ) ⊆ S := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({c₀, d₀, e₀} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp [hdc.symm, hec.symm]), card_pair hed.symm]
    rw [card_sdiff, inter_eq_left.2 hsub, hS, h3]
  obtain ⟨a₀, b₀, hab, hrem⟩ := card_eq_two.1 hremc
  have haM : a₀ ∈ S \ {c₀, d₀, e₀} := hrem.symm ▸ (by simp : a₀ ∈ ({a₀, b₀} : Finset ℕ))
  have hbM : b₀ ∈ S \ {c₀, d₀, e₀} := hrem.symm ▸ (by simp : b₀ ∈ ({a₀, b₀} : Finset ℕ))
  have haS : a₀ ∈ S := (mem_sdiff.1 haM).1; have hbS : b₀ ∈ S := (mem_sdiff.1 hbM).1
  have han : a₀ ≠ c₀ ∧ a₀ ≠ d₀ ∧ a₀ ≠ e₀ := by
    have := (mem_sdiff.1 haM).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
  have hbn : b₀ ≠ c₀ ∧ b₀ ≠ d₀ ∧ b₀ ≠ e₀ := by
    have := (mem_sdiff.1 hbM).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
  let e : Fin 5 → ℕ := ![a₀, b₀, c₀, d₀, e₀]
  have he : Function.Injective e := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  have hSeq : S = univ.image e := (eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx; fin_cases i <;> dsimp [e] <;> assumption)
    (by rw [card_image_of_injective _ he, card_univ, Fintype.card_fin, hS])).symm
  have hSF : S ∈ ctx.F := by
    have hU : A₁ ∪ A₂ = S := eq_of_subset_of_card_le (union_subset hA₁S hA₂S) (by
      have hne : A₁ ≠ A₁ ∪ A₂ := fun h => hA12 (eq_of_subset_of_card_le
        (h ▸ subset_union_right) (by omega)).symm
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, hne⟩); omega)
    exact hU ▸ ctx.closed _ hA₁ _ hA₂
  have hSU : S ⊆ ground ctx.F := subset_ground hSF
  have hUScard : (ground ctx.F \ S).card = 6 := by
    rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card, hS]
  let wS : Fin 5 → ℕ := ![4, 4, 4, 4, 4]
  let w := mkWeight e wS 1
  have hwt : ∀ s : Finset (Fin 5), wt_l32 (encFin s) = ∑ i ∈ s, wS i :=
    Vaughan.sum_fin_eq_wt5 4 4 4 4 4
  have htotW : (∑ i : Fin 5, wS i) + (11 - 5) * 1 = 26 := by decide
  have hwt_pos : 0 < ∑ x ∈ ground ctx.F, w x := by
    rw [ctx.sum_mkWeight_ground he (hSeq ▸ hSU) wS 1, htotW]; omega
  have hcode1 : encFin (pullFin e A₁) = 15 := by
    have : A₁ = ({0, 1, 2, 3} : Finset (Fin 5)).image e := by
      rw [hA1eq, hSeq]; ext x; simp only [mem_erase, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨hne, i, hi⟩ => ⟨i, by subst hi; fin_cases i <;> simp [e] at hne ⊢, hi⟩,
        fun ⟨i, hi, hix⟩ => ⟨by subst hix; fin_cases i <;> simp [e] at hi ⊢ <;> tauto, i, hix⟩⟩
    rw [this, encFin_pullFin_image he]; decide
  have hcode2 : encFin (pullFin e A₂) = 23 := by
    have : A₂ = ({0, 1, 2, 4} : Finset (Fin 5)).image e := by
      rw [hA2eq, hSeq]; ext x; simp only [mem_erase, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨hne, i, hi⟩ => ⟨i, by subst hi; fin_cases i <;> simp [e] at hne ⊢, hi⟩,
        fun ⟨i, hi, hix⟩ => ⟨by subst hix; fin_cases i <;> simp [e] at hi ⊢ <;> tauto, i, hix⟩⟩
    rw [this, encFin_pullFin_image he]; decide
  have hcode3 : encFin (pullFin e A₃) = 27 := by
    have : A₃ = ({0, 1, 3, 4} : Finset (Fin 5)).image e := by
      rw [hA3eq, hSeq]; ext x; simp only [mem_erase, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨hne, i, hi⟩ => ⟨i, by subst hi; fin_cases i <;> simp [e] at hne ⊢, hi⟩,
        fun ⟨i, hi, hix⟩ => ⟨by subst hix; fin_cases i <;> simp [e] at hi ⊢ <;> tauto, i, hix⟩⟩
    rw [this, encFin_pullFin_image he]; decide
  have hcl15 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 15 ∈ ctx.sliceCodes e K := fun K =>
    hcode1 ▸ ctx.sliceCodes_closed_of_mem e K hA₁ (hSeq ▸ hA₁S)
  have hcl23 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 23 ∈ ctx.sliceCodes e K := fun K =>
    hcode2 ▸ ctx.sliceCodes_closed_of_mem e K hA₂ (hSeq ▸ hA₂S)
  have hcl27 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 27 ∈ ctx.sliceCodes e K := fun K =>
    hcode3 ▸ ctx.sliceCodes_closed_of_mem e K hA₃ (hSeq ▸ hA₃S)
  have hshare : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ x ∈ ctx.sliceCodes e K, ((wt_l32 x : ℤ) - (13 - (K.card : ℤ))) := by
    intro K hK
    rw [hSeq, ctx.sliceShare_eq_codes_sum he (hSeq ▸ hSU) wS 1 (hSeq ▸ hK) hwt, htotW]
    conv_rhs => rw [mul_sum]
    exact sum_congr rfl fun x _ => by push_cast; ring
  have hshareCard : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ X ∈ slice ctx.F S K, (4 * (X.card : ℤ) + (K.card : ℤ) - 13) := by
    intro K hK
    rw [ctx.sliceShare_eq_sum hSU w hK]
    conv_rhs => rw [mul_sum]
    have htot := ctx.sum_mkWeight_ground he (hSeq ▸ hSU) wS 1
    rw [htotW] at htot
    refine sum_congr rfl fun X hX => ?_
    have hXS : X ⊆ S := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
    have hXsum : ∑ a ∈ X, (w a : ℤ) = 4 * (X.card : ℤ) := by
      have h4 : ∀ a ∈ X, (w a : ℤ) = 4 := fun a ha => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 (hSeq ▸ hXS ha)
        simp only [w, mkWeight_apply he wS 1 i, wS]; fin_cases i <;> rfl
      rw [sum_congr rfl h4, sum_const, nsmul_eq_mul]; ring
    have hKsum : ∑ a ∈ K, (w a : ℤ) = (K.card : ℤ) := by
      have h1 : ∀ a ∈ K, (w a : ℤ) = 1 := fun a ha => by
        simp [w, mkWeight_outside wS 1 (hSeq ▸ (mem_sdiff.1 (hK ha)).2)]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    have hUsum : ∑ a ∈ ground ctx.F, (w a : ℤ) = 26 := by rw [← Nat.cast_sum, htot]; rfl
    rw [hXsum, hKsum, hUsum]; ring
  have hk0 : 0 ≤ ctx.sliceShare S w ∅ := by
    rw [hshareCard (empty_subset _)]
    set sl := slice ctx.F S ∅
    have hd0 : Disjoint (∅ : Finset ℕ) S := disjoint_empty_left S
    have hcore : ({∅, A₁, A₂, A₃, S} : Finset (Finset ℕ)) ⊆ sl := fun X hX => by
      simp only [mem_insert, mem_singleton] at hX
      rw [mem_slice_iff_union hd0]
      rcases hX with rfl | rfl | rfl | rfl | rfl
      · exact ⟨empty_subset S, by simpa using ctx.empty_mem⟩
      · exact ⟨hA₁S, by simpa using hA₁⟩
      · exact ⟨hA₂S, by simpa using hA₂⟩
      · exact ⟨hA₃S, by simpa using hA₃⟩
      · exact ⟨subset_rfl, by simpa using hSF⟩
    rw [← union_sdiff_of_subset hcore, sum_union disjoint_sdiff]
    have h0n1 : (∅ : Finset ℕ) ≠ A₁ := fun h => by rw [← h] at hc₁; simp at hc₁
    have h0n2 : (∅ : Finset ℕ) ≠ A₂ := fun h => by rw [← h] at hc₂; simp at hc₂
    have h0n3 : (∅ : Finset ℕ) ≠ A₃ := fun h => by rw [← h] at hc₃; simp at hc₃
    have h0nS : (∅ : Finset ℕ) ≠ S := fun h => by rw [← h] at hS; simp at hS
    have h1nS : A₁ ≠ S := fun h => by rw [h, hS] at hc₁; omega
    have h2nS : A₂ ≠ S := fun h => by rw [h, hS] at hc₂; omega
    have h3nS : A₃ ≠ S := fun h => by rw [h, hS] at hc₃; omega
    have hsumCore : ∑ X ∈ ({∅, A₁, A₂, A₃, S} : Finset (Finset ℕ)),
        (4 * (X.card : ℤ) + ((∅ : Finset ℕ).card : ℤ) - 13) = 3 := by
      rw [sum_insert (by simp [h0n1, h0n2, h0n3, h0nS]), sum_insert (by simp [hA12, hA13, h1nS]),
        sum_insert (by simp [hA23, h2nS]), sum_insert (by simp [h3nS]), sum_singleton]
      simp [hc₁, hc₂, hc₃, hS]
    set B3 := (sl \ {∅, A₁, A₂, A₃, S}).filter (·.card = 3)
    have hB3le : B3.card ≤ 2 := by
      by_contra hgt
      obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (by omega : 3 ≤ B3.card)
      obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := card_eq_three.1 hTc
      have hX := mem_filter.1 (hTs (by simp : X ∈ ({X, Y, Z} : Finset (Finset ℕ))))
      have hY := mem_filter.1 (hTs (by simp : Y ∈ ({X, Y, Z} : Finset (Finset ℕ))))
      have hZ := mem_filter.1 (hTs (by simp : Z ∈ ({X, Y, Z} : Finset (Finset ℕ))))
      obtain ⟨hXS, hXF⟩ := (mem_slice_iff_union hd0).1 (mem_sdiff.1 hX.1).1
      obtain ⟨hYS, hYF⟩ := (mem_slice_iff_union hd0).1 (mem_sdiff.1 hY.1).1
      obtain ⟨hZS, hZF⟩ := (mem_slice_iff_union hd0).1 (mem_sdiff.1 hZ.1).1
      exact ctx.no_three_triples_in_five hS (by simpa using hXF) (by simpa using hYF)
        (by simpa using hZF) hXS hYS hZS hXY hXZ hYZ hX.2 hY.2 hZ.2
    have hrest : -2 ≤ ∑ X ∈ sl \ {∅, A₁, A₂, A₃, S},
        (4 * (X.card : ℤ) + ((∅ : Finset ℕ).card : ℤ) - 13) := by
      rw [← sum_filter_add_sum_filter_not _ (·.card = 3)]
      have hm1 : ∀ X ∈ B3, (4 * (X.card : ℤ) + ((∅ : Finset ℕ).card : ℤ) - 13) = -1 :=
        fun X hX => by
        rw [(mem_filter.1 hX).2]; simp
      have h1 : ∑ X ∈ B3, (4 * (X.card : ℤ) + ((∅ : Finset ℕ).card : ℤ) - 13) = -(B3.card : ℤ) := by
        rw [sum_congr rfl hm1, sum_const, nsmul_eq_mul]; ring
      have h2 : 0 ≤ ∑ X ∈ (sl \ {∅, A₁, A₂, A₃, S}).filter (fun X => ¬ X.card = 3),
          (4 * (X.card : ℤ) + ((∅ : Finset ℕ).card : ℤ) - 13) := sum_nonneg fun X hX => by
        obtain ⟨hXd, hXc3⟩ := mem_filter.1 hX
        obtain ⟨hXsl, hXnC⟩ := mem_sdiff.1 hXd
        obtain ⟨_, hXF0⟩ := (mem_slice_iff_union hd0).1 hXsl
        have hXge3 := ctx.three_le_card (by simpa using hXF0) (fun h => hXnC (h ▸ by simp))
        simp; omega
      linarith
    linarith
  have hk_ge : ∀ K ∈ ctx.F.image (· \ S),
      (K.card = 1 ∨ K.card = 2 ∨ K.card = 4 → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 3 → K ∉ ctx.F → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 3 → K ∈ ctx.F → -20 ≤ ctx.sliceShare S w K) ∧
      (K.card = 5 → K ∉ ctx.F → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 5 → K ∈ ctx.F → 40 ≤ ctx.sliceShare S w K) ∧
      (K.card = 6 → K ∉ ctx.F → 26 ≤ ctx.sliceShare S w K) ∧
      (K.card = 6 → K ∈ ctx.F → 56 ≤ ctx.sliceShare S w K) := by
    intro K hKB
    have hKsub : K ⊆ ground ctx.F \ S := ctx.base_subset_sdiff hKB
    have hKdS : Disjoint K S := disjoint_sdiff.symm.mono_left hKsub
    have hKdI : Disjoint K (univ.image e) := hSeq ▸ hKdS
    have hKdisj : ∀ i : Fin 5, e i ∉ K := fun i hi =>
      (mem_sdiff.1 (hKsub hi)).2 (hSeq.symm ▸ mem_image.2 ⟨i, mem_univ i, rfl⟩)
    have hBlt := ctx.sliceCodes_lt e K
    have hBne := ctx.sliceCodes_nonempty e (hSeq ▸ hKB)
    have hBuc := ctx.sliceCodes_unionClosed e K
    have h15K := hcl15 K; have h23K := hcl23 K; have h27K := hcl27 K
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (hc | hc | hc)
      · rw [hshareCard hKsub]; linarith [ctx.uniform5_k1_nonneg hS hSF hKB hKdS hc]
      · rw [hshare hKsub, hc, show (13 : ℤ) - ((2 : ℕ) : ℤ) = 11 by norm_num]
        have hpos : 0 ≤ ∑ x ∈ ctx.sliceCodes e K, ((wt_l32 x : ℤ) - 11) := by
          refine l32_k2 hBlt hBne hBuc h15K h23K h27K
            (fun h0 => ctx.no_card_two ((ctx.zero_mem_sliceCodes_iff e hKdI).1 h0) hc) ?_
          have hset : ({1, 2, 4, 8, 16} : Finset ℕ) = univ.image (fun i : Fin 5 => 2 ^ i.val) := by
            decide
          rw [hset, ctx.card_pow2_filter_sliceCodes he hKdI]
          by_contra hgt
          obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq
            (by omega : 2 ≤ (univ.filter (fun i : Fin 5 => insert (e i) K ∈ ctx.F)).card)
          obtain ⟨i1, i2, h12i, rfl⟩ := card_eq_two.1 hTc
          have hf1 : insert (e i1) K ∈ ctx.F :=
            (mem_filter.1 (hTs (by simp : i1 ∈ ({i1, i2} : Finset (Fin 5))))).2
          have hf2 : insert (e i2) K ∈ ctx.F :=
            (mem_filter.1 (hTs (by simp : i2 ∈ ({i1, i2} : Finset (Fin 5))))).2
          have hneq : insert (e i1) K ≠ insert (e i2) K := fun heq => by
            rcases mem_insert.1 (heq ▸ mem_insert_self (e i1) K) with h | h
            · exact h12i (he h)
            · exact hKdisj i1 h
          have hge2 : 2 ≤ (insert (e i1) K ∩ insert (e i2) K).card :=
            hc ▸ card_le_card (subset_inter (subset_insert _ _) (subset_insert _ _))
          exact absurd (ctx.card_inter_triples_le_one hf1 hf2 hneq
            (by rw [card_insert_of_notMem (hKdisj i1), hc])
            (by rw [card_insert_of_notMem (hKdisj i2), hc])) (by omega)
        linarith
      · rw [hshare hKsub, hc, show (13 : ℤ) - ((4 : ℕ) : ℤ) = 9 by norm_num]
        linarith [l32_k4 hBlt hBne hBuc h15K h23K h27K]
    · intro hc hnF; rw [hshare hKsub, hc, show (13 : ℤ) - ((3 : ℕ) : ℤ) = 10 by norm_num]
      linarith [l32_k3_no0 hBlt hBne hBuc h15K h23K h27K
        (fun h0 => hnF ((ctx.zero_mem_sliceCodes_iff e hKdI).1 h0))]
    · intro hc hF; rw [hshare hKsub, hc, show (13 : ℤ) - ((3 : ℕ) : ℤ) = 10 by norm_num]
      linarith [l32_k3_in0 hBlt hBne hBuc h15K h23K h27K
          ((ctx.zero_mem_sliceCodes_iff e hKdI).2 hF)]
    · intro hc hnF; rw [hshare hKsub, hc, show (13 : ℤ) - ((5 : ℕ) : ℤ) = 8 by norm_num]
      linarith [l32_k5_no0 hBlt hBne hBuc h15K h23K h27K
        (fun h0 => hnF ((ctx.zero_mem_sliceCodes_iff e hKdI).1 h0))]
    · intro hc hF; rw [hshare hKsub, hc, show (13 : ℤ) - ((5 : ℕ) : ℤ) = 8 by norm_num]
      linarith [l32_k5_in0 hBlt hBne hBuc h15K h23K h27K
          ((ctx.zero_mem_sliceCodes_iff e hKdI).2 hF)]
    · intro hc hnF; rw [hshare hKsub, hc, show (13 : ℤ) - ((6 : ℕ) : ℤ) = 7 by norm_num]
      linarith [l32_k6_no0 hBlt hBne hBuc h15K h23K h27K
        (fun h0 => hnF ((ctx.zero_mem_sliceCodes_iff e hKdI).1 h0))]
    · intro hc hF; rw [hshare hKsub, hc, show (13 : ℤ) - ((6 : ℕ) : ℤ) = 7 by norm_num]
      linarith [l32_k6_in0 hBlt hBne hBuc h15K h23K h27K
          ((ctx.zero_mem_sliceCodes_iff e hKdI).2 hF)]
  set U := ground ctx.F
  set G := ctx.F.filter (fun K => K ⊆ U \ S ∧ K.card = 3)
  have hGle4 : G.card ≤ 4 := ctx.card_triples_sub_le_four (by omega)
  have hGsub : ∀ K ∈ G, K ∈ ctx.F.image (· \ S) ∧ K ≠ ∅ ∧ K ≠ U \ S := fun K hK => by
    obtain ⟨hKF, hKsub, hKc⟩ := mem_filter.1 hK
    exact ⟨mem_image.2 ⟨K, hKF, sdiff_eq_left.2 (disjoint_sdiff.symm.mono_left hKsub)⟩,
      fun h => by rw [h] at hKc; simp at hKc, fun h => by rw [h, hUScard] at hKc; omega⟩
  have hnonbad : ∀ K ∈ ctx.F.image (· \ S), K ≠ ∅ → K ≠ U \ S → K ∉ G →
      0 ≤ ctx.sliceShare S w K := by
    intro K hKB hne0 hneT hnG
    have hKsub : K ⊆ U \ S := ctx.base_subset_sdiff hKB
    have hKpos : 0 < K.card := card_pos.2 (nonempty_iff_ne_empty.2 hne0)
    have hKlt : K.card < 6 := by
      have hle : K.card ≤ 6 := (card_le_card hKsub).trans hUScard.le
      by_contra hge; exact hneT (eq_of_subset_of_card_le hKsub (by omega))
    have hc := hk_ge K hKB
    rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 ∨ K.card = 5
        by omega) with h | h | h | h | h
    · exact hc.1 (Or.inl h)
    · exact hc.1 (Or.inr (Or.inl h))
    · exact hc.2.1 h (fun hF => hnG (mem_filter.2 ⟨hF, hKsub, h⟩))
    · exact hc.1 (Or.inr (Or.inr h))
    · by_cases hF : K ∈ ctx.F
      · linarith [hc.2.2.2.2.1 h hF]
      · exact hc.2.2.2.1 h hF
  have hBad : ∀ K ∈ G, -20 ≤ ctx.sliceShare S w K := fun K hK =>
    (hk_ge K (hGsub K hK).1).2.2.1 (mem_filter.1 hK).2.2 (mem_filter.1 hK).1
  have hTop26 : 26 ≤ ctx.sliceShare S w (U \ S) := by
    have hc := hk_ge (U \ S) (ctx.top_mem_bases S)
    by_cases hF : U \ S ∈ ctx.F
    · linarith [hc.2.2.2.2.2.2 hUScard hF]
    · exact hc.2.2.2.2.2.1 hUScard hF
  by_cases hG1 : G.card ≤ 1
  · have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w G hGsub hk0 hTop26 hBad hnonbad
    exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by omega)
  by_cases hG2 : G.card = 2
  · obtain ⟨A, B, hAB, hGeq⟩ := card_eq_two.1 hG2
    have hA := mem_filter.1 (hGeq.symm ▸ (by simp : A ∈ ({A, B} : Finset (Finset ℕ))))
    have hB := mem_filter.1 (hGeq.symm ▸ (by simp : B ∈ ({A, B} : Finset (Finset ℕ))))
    have hi := ctx.card_inter_triples_le_one hA.1 hB.1 hAB hA.2.2 hB.2.2
    have hu : 5 ≤ (A ∪ B).card := by have := card_union_add_card_inter A B; omega
    have hule : (A ∪ B).card ≤ 6 := (card_le_card (union_subset hA.2.1 hB.2.1)).trans hUScard.le
    by_cases hu6 : (A ∪ B).card = 6
    · have hUeq : A ∪ B = U \ S := eq_of_subset_of_card_le (union_subset hA.2.1 hB.2.1) (by omega)
      have hTop56 : 56 ≤ ctx.sliceShare S w (U \ S) :=
        (hk_ge (U \ S) (ctx.top_mem_bases S)).2.2.2.2.2.2 hUScard (hUeq ▸ ctx.closed A hA.1 B hB.1)
      have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w G hGsub hk0 hTop56 hBad hnonbad
      exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by omega)
    · have hu5 : (A ∪ B).card = 5 := by omega
      set W := A ∪ B
      have hWF : W ∈ ctx.F := ctx.closed A hA.1 B hB.1
      have hWB : W ∈ ctx.F.image (· \ S) := mem_image.2
        ⟨W, hWF, sdiff_eq_left.2 (disjoint_sdiff.symm.mono_left (union_subset hA.2.1 hB.2.1))⟩
      have hW40 : 40 ≤ ctx.sliceShare S w W := (hk_ge W hWB).2.2.2.2.1 hu5 hWF
      have hsum := ctx.sum_bases_ge_of_partition_extra hSU (by omega) w G hGsub hWB
        (fun h => by rw [h] at hu5; simp at hu5) (fun h => by rw [h, hUScard] at hu5; omega)
        (fun h => by have := (mem_filter.1 h).2.2; omega) hk0 hTop26 hW40 hBad hnonbad
      exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by omega)
  obtain ⟨hTopF, W, hWF, hWsub, hW5⟩ := ctx.exists_five_and_top_of_three_triples_in_six hUScard G
    (fun K hK => ⟨(mem_filter.1 hK).1, (mem_filter.1 hK).2.1, (mem_filter.1 hK).2.2⟩) (by omega)
  have hTop56 : 56 ≤ ctx.sliceShare S w (U \ S) :=
    (hk_ge (U \ S) (ctx.top_mem_bases S)).2.2.2.2.2.2 hUScard hTopF
  have hWB : W ∈ ctx.F.image (· \ S) := mem_image.2
    ⟨W, hWF, sdiff_eq_left.2 (disjoint_sdiff.symm.mono_left hWsub)⟩
  have hW40 : 40 ≤ ctx.sliceShare S w W := (hk_ge W hWB).2.2.2.2.1 hW5 hWF
  have hsum := ctx.sum_bases_ge_of_partition_extra hSU (by omega) w G hGsub hWB
    (fun h => by rw [h] at hW5; simp at hW5) (fun h => by rw [h, hUScard] at hW5; omega)
    (fun h => by have := (mem_filter.1 h).2.2; omega) hk0 hTop56 hW40 hBad hnonbad
  exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by omega)

/-! ### 4. Lemma 3.3: no three 4-sets share 3 elements -/

private theorem card_pairs_in_quad_le {L : Finset ℕ} (hL : L.card = 4)
    {B : Finset (Finset ℕ)}
    (hnotri : ∀ T ⊆ L, T.card = 3 → ((T.powersetCard 2).filter (· ∈ B)).card ≤ 2) :
    ((L.powersetCard 2).filter (· ∈ B)).card ≤ 4 ∧
      (UnionClosed B → L ∉ B → ((L.powersetCard 2).filter (· ∈ B)).card ≤ 2) := by
  set E := (L.powersetCard 2).filter (· ∈ B)
  have h1 : E.card ≤ 4 := by
    by_contra hgt
    have hEsub : E ⊆ L.powersetCard 2 := filter_subset _ _
    have hLP6 : (L.powersetCard 2).card = 6 := by rw [card_powersetCard, hL]; rfl
    have hdiff : (L.powersetCard 2 \ E).card ≤ 1 := by
      rw [card_sdiff, inter_eq_left.2 hEsub, hLP6]; omega
    have hexT : ∃ T ⊆ L, T.card = 3 ∧ T.powersetCard 2 ⊆ E := by
      by_cases hemp : (L.powersetCard 2 \ E) = ∅
      · obtain ⟨x, hxL⟩ := card_pos.1 (by omega : 0 < L.card)
        refine ⟨L.erase x, erase_subset x L, by rw [card_erase_of_mem hxL, hL], fun e he => ?_⟩
        have heLP : e ∈ L.powersetCard 2 := mem_powersetCard.2
          ⟨(mem_powersetCard.1 he).1.trans (erase_subset x L), (mem_powersetCard.1 he).2⟩
        by_contra hnE; exact notMem_empty e (hemp ▸ mem_sdiff.2 ⟨heLP, hnE⟩)
      · obtain ⟨e0, he0⟩ := nonempty_iff_ne_empty.2 hemp
        obtain ⟨he0LP, _⟩ := mem_sdiff.1 he0
        obtain ⟨he0L, he0c⟩ := mem_powersetCard.1 he0LP
        obtain ⟨x, hxe0⟩ := card_pos.1 (by omega : 0 < e0.card)
        refine ⟨L.erase x, erase_subset x L, by rw [card_erase_of_mem (he0L hxe0), hL],
          fun e he => ?_⟩
        have heLP : e ∈ L.powersetCard 2 := mem_powersetCard.2
          ⟨(mem_powersetCard.1 he).1.trans (erase_subset x L), (mem_powersetCard.1 he).2⟩
        by_contra hnE
        have h1c : (L.powersetCard 2 \ E).card = 1 := by have := card_pos.2 ⟨e0, he0⟩; omega
        obtain ⟨z, hz⟩ := card_eq_one.1 h1c
        have h1e : e = z := mem_singleton.1 (hz ▸ mem_sdiff.2 ⟨heLP, hnE⟩)
        have h2e : e0 = z := mem_singleton.1 (hz ▸ he0)
        have hxe : x ∈ e := (h1e.trans h2e.symm) ▸ hxe0
        exact (mem_erase.1 ((mem_powersetCard.1 he).1 hxe)).1 rfl
    obtain ⟨T, hTL, hTc, hTE⟩ := hexT
    have h3 : 3 ≤ ((T.powersetCard 2).filter (· ∈ B)).card := by
      have : (T.powersetCard 2).filter (· ∈ B) = T.powersetCard 2 :=
        filter_true_of_mem fun e he => (mem_filter.1 (hTE he)).2
      rw [this, card_powersetCard, hTc]; decide
    exact absurd (hnotri T hTL hTc) (by omega)
  refine ⟨h1, fun huc hLnB => ?_⟩
  by_contra hgt
  obtain ⟨H, hHE, hHc⟩ := exists_subset_card_eq (by omega : 3 ≤ E.card)
  obtain ⟨e1, e2, e3, h12, h13, h23, rfl⟩ := card_eq_three.1 hHc
  have he1 := mem_filter.1 (hHE (by simp : e1 ∈ ({e1, e2, e3} : Finset (Finset ℕ))))
  have he2 := mem_filter.1 (hHE (by simp : e2 ∈ ({e1, e2, e3} : Finset (Finset ℕ))))
  have he3 := mem_filter.1 (hHE (by simp : e3 ∈ ({e1, e2, e3} : Finset (Finset ℕ))))
  have h1L := mem_powersetCard.1 he1.1
  have h2L := mem_powersetCard.1 he2.1
  have h3L := mem_powersetCard.1 he3.1
  have huL : e1 ∪ e2 ∪ e3 ⊆ L := union_subset (union_subset h1L.1 h2L.1) h3L.1
  have hlt4 : (e1 ∪ e2 ∪ e3).card < 4 := by
    by_contra hge
    have heq : e1 ∪ e2 ∪ e3 = L := eq_of_subset_of_card_le huL (by omega)
    exact hLnB (heq ▸ huc _ (huc _ he1.2 _ he2.2) _ he3.2)
  have hge3 : 3 ≤ (e1 ∪ e2 ∪ e3).card := by
    have hlt2 : e1.card < (e1 ∪ e2).card := card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨subset_union_left, fun h => h12 (eq_of_subset_of_card_le (h ▸ subset_union_right)
          (by omega)).symm⟩)
    have hle : (e1 ∪ e2).card ≤ (e1 ∪ e2 ∪ e3).card := card_le_card subset_union_left
    omega
  set T := e1 ∪ e2 ∪ e3
  have hsubT : ({e1, e2, e3} : Finset (Finset ℕ)) ⊆ (T.powersetCard 2).filter (· ∈ B) :=
    fun e he => by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_union_left.trans subset_union_left, h1L.2⟩,
          he1.2⟩
    · exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_union_right.trans subset_union_left, h2L.2⟩,
          he2.2⟩
    · exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_union_right, h3L.2⟩, he3.2⟩
  have hcard3 : 3 ≤ ((T.powersetCard 2).filter (· ∈ B)).card :=
    (by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23] :
      3 ≤ ({e1, e2, e3} : Finset (Finset ℕ)).card).trans (card_le_card hsubT)
  exact absurd (hnotri T huL (by omega)) (by omega)

/-- Graph covering lemma on a 6-set `S`: if `B ⊆ P(S)` is union-closed and contains at least 11
pairs, then at least 5 of the 5-subsets of `S` lie in `B` (and all 6 if at least 12 pairs). -/
private theorem card_five_of_pairs_in_six {S : Finset ℕ} (hSc : S.card = 6)
    {B : Finset (Finset ℕ)} (hBsub : B ⊆ S.powerset) (hBuc : UnionClosed B) :
    (11 ≤ (B.filter (·.card = 2)).card → 5 ≤ (B.filter (·.card = 5)).card) ∧
      (12 ≤ (B.filter (·.card = 2)).card → (B.filter (·.card = 5)).card = 6) := by
  let p := fun i => (B.filter (·.card = i)).card
  have hdeg_le5 : ∀ x ∈ S, ((B.filter (·.card = 2)).filter (x ∈ ·)).card ≤ 5 := fun x hxS => by
    have hsub : (B.filter (·.card = 2)).filter (x ∈ ·) ⊆
        (S.erase x).image (fun y => ({x, y} : Finset ℕ)) := by
      intro P hP; obtain ⟨hP2, hxP⟩ := mem_filter.1 hP
      obtain ⟨hPB, hPc⟩ := mem_filter.1 hP2
      obtain ⟨y, hy⟩ := card_eq_one.1 (by rw [card_erase_of_mem hxP, hPc] : (P.erase x).card = 1)
      have hyM : y ∈ P.erase x := hy ▸ mem_singleton_self y
      exact mem_image.2 ⟨y, mem_erase.2 ⟨(mem_erase.1 hyM).1,
        mem_powerset.1 (hBsub hPB) (mem_erase.1 hyM).2⟩, by rw [← hy, insert_erase hxP]⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem hxS, hSc]))
  have hGx_card : ∀ x ∈ S,
      ((B.filter (·.card = 2)).filter (· ⊆ S.erase x)).card +
        ((B.filter (·.card = 2)).filter (x ∈ ·)).card = (B.filter (·.card = 2)).card :=
          fun x _ => by
    have hcomp : (B.filter (·.card = 2)).filter (· ⊆ S.erase x) =
        (B.filter (·.card = 2)).filter (fun P => ¬ x ∈ P) := by
      ext P; simp only [mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hx => (mem_erase.1 (h2 hx)).1 rfl⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun y hy => mem_erase.2 ⟨fun h => h2 (h ▸ hy),
          mem_powerset.1 (hBsub h1.1) hy⟩⟩⟩
    rw [hcomp, add_comm]; exact card_filter_add_not _ _
  have hEsub : B.filter (·.card = 2) ⊆ S.powersetCard 2 := fun X hX =>
    mem_powersetCard.2 ⟨mem_powerset.1 (hBsub (mem_filter.1 hX).1), (mem_filter.1 hX).2⟩
  refine ⟨fun hp2 => ?_, fun hp2 => ?_⟩
  · set Miss := S.powersetCard 2 \ B.filter (·.card = 2)
    have hMle4 : Miss.card ≤ 4 := by
      have h15 : (S.powersetCard 2).card = 15 := by rw [card_powersetCard, hSc]; rfl
      rw [card_sdiff, inter_eq_left.2 hEsub, h15]; omega
    have hisol : ∀ x ∈ S, S.erase x ∉ B → ∃ y ∈ S.erase x,
        ∀ z ∈ (S.erase x).erase y, ({y, z} : Finset ℕ) ∈ Miss := by
      intro x hxS hxnB
      set Gx := (B.filter (·.card = 2)).filter (· ⊆ S.erase x)
      have hne : Gx.Nonempty := card_pos.1 (by
        have h1 := hGx_card x hxS; change Gx.card + _ = _ at h1; have := hdeg_le5 x hxS; omega)
      have hUmem : Gx.biUnion id ∈ B := biUnion_id_mem hBuc
        (fun P hP => (mem_filter.1 (mem_filter.1 hP).1).1) hne
      have hUsub : Gx.biUnion id ⊆ S.erase x := biUnion_subset.2 fun P hP => (mem_filter.1 hP).2
      obtain ⟨y, hySx, hynU⟩ : ∃ y ∈ S.erase x, y ∉ Gx.biUnion id := by
        by_contra hno; push Not at hno
        exact hxnB ((Subset.antisymm hUsub hno) ▸ hUmem)
      refine ⟨y, hySx, fun z hz => mem_sdiff.2 ⟨mem_powersetCard.2 ⟨?_,
          card_pair (mem_erase.1 hz).1.symm⟩,
        fun hmem => hynU (mem_biUnion.2 ⟨{y, z}, mem_filter.2 ⟨hmem, ?_⟩, by simp⟩)⟩⟩
      · intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact (mem_erase.1 hySx).2
        · exact (mem_erase.1 (mem_erase.1 hz).2).2
      · intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hySx
        · exact (mem_erase.1 hz).2
    have hbad1 : (S.filter (fun x => S.erase x ∉ B)).card ≤ 1 := by
      by_contra hgt
      obtain ⟨x1, hx1f, x2, hx2f, h12⟩ := one_lt_card.1
        (by omega : 1 < (S.filter (fun x => S.erase x ∉ B)).card)
      obtain ⟨hx1S, hx1nB⟩ := mem_filter.1 hx1f; obtain ⟨hx2S, hx2nB⟩ := mem_filter.1 hx2f
      obtain ⟨y1, hy1, hM1⟩ := hisol x1 hx1S hx1nB; obtain ⟨y2, hy2, hM2⟩ := hisol x2 hx2S hx2nB
      set E1 := ((S.erase x1).erase y1).image (fun z => ({y1, z} : Finset ℕ))
      have hE1sub : E1 ⊆ Miss := fun P hP => by
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hP; exact hM1 z hz
      have hE1c : E1.card = 4 := by
        rw [card_image_of_injOn, card_erase_of_mem hy1, card_erase_of_mem hx1S, hSc]
        intro z1 hz1 z2 _ heq; dsimp only at heq
        have hz1m : z1 ∈ ({y1, z1} : Finset ℕ) := by simp
        rw [heq] at hz1m
        rcases mem_insert.1 hz1m with h | h
        · exact absurd h (mem_erase.1 hz1).1
        · exact mem_singleton.1 h
      have hE1eq : E1 = Miss := eq_of_subset_of_card_le hE1sub (by omega)
      by_cases hy12 : y1 = y2
      · subst hy12
        have hx1m : x1 ∈ (S.erase x2).erase y1 :=
          mem_erase.2 ⟨(mem_erase.1 hy1).1.symm, mem_erase.2 ⟨h12, hx1S⟩⟩
        obtain ⟨z, hz, heq⟩ := mem_image.1 (hE1eq ▸ hM2 x1 hx1m)
        have hx1e : x1 ∈ ({y1, z} : Finset ℕ) := heq.symm ▸ (by simp : x1 ∈ ({y1, x1} : Finset ℕ))
        simp only [mem_insert, mem_singleton] at hx1e
        rcases hx1e with h | h
        · exact (mem_erase.1 hy1).1 h.symm
        · exact (mem_erase.1 (mem_erase.1 hz).2).1 h.symm
      · have hpos : 0 < (((S.erase x2).erase y2).erase y1).card := by
          have hc : ((S.erase x2).erase y2).card = 4 := by
            rw [card_erase_of_mem hy2, card_erase_of_mem hx2S, hSc]
          by_cases h : y1 ∈ (S.erase x2).erase y2
          · rw [card_erase_of_mem h, hc]; omega
          · rw [erase_eq_of_notMem h, hc]; omega
        obtain ⟨z, hz⟩ := card_pos.1 hpos
        obtain ⟨w, _, heq⟩ := mem_image.1 (hE1eq ▸ hM2 z (mem_of_mem_erase hz))
        have hy1m : y1 ∈ ({y2, z} : Finset ℕ) := heq ▸ (by simp : y1 ∈ ({y1, w} : Finset ℕ))
        simp only [mem_insert, mem_singleton] at hy1m
        rcases hy1m with h | h
        · exact hy12 h
        · exact (mem_erase.1 hz).1 h.symm
    have hgood5 : 5 ≤ (S.filter (fun x => S.erase x ∈ B)).card := by
      have := card_filter_add_not S (fun x => S.erase x ∈ B); omega
    have hsub : (S.filter (fun x => S.erase x ∈ B)).image (S.erase ·) ⊆ B.filter (·.card = 5) := by
      intro Y hY; obtain ⟨x, hx, rfl⟩ := mem_image.1 hY
      exact mem_filter.2 ⟨(mem_filter.1 hx).2, by rw [card_erase_of_mem (mem_filter.1 hx).1, hSc]⟩
    calc
      5 ≤ (S.filter (fun x => S.erase x ∈ B)).card := hgood5
      _ = ((S.filter (fun x => S.erase x ∈ B)).image (S.erase ·)).card := by
        rw [card_image_of_injOn]; intro x hx y _ hxy; dsimp only at hxy; by_contra hne
        have : x ∈ S.erase y := mem_erase.2 ⟨hne, (mem_filter.1 hx).1⟩
        rw [← hxy] at this; exact (mem_erase.1 this).1 rfl
      _ ≤ (B.filter (·.card = 5)).card := card_le_card hsub
  · have hall : ∀ x ∈ S, S.erase x ∈ B := fun x hxS => by
      by_contra hxnB
      set Gx := (B.filter (·.card = 2)).filter (· ⊆ S.erase x)
      have hGxc : 7 ≤ Gx.card := by
        have h1 := hGx_card x hxS; change Gx.card + _ = _ at h1; have := hdeg_le5 x hxS; omega
      have hUmem : Gx.biUnion id ∈ B := biUnion_id_mem hBuc
        (fun P hP => (mem_filter.1 (mem_filter.1 hP).1).1) (card_pos.1 (by omega))
      have hUsub : Gx.biUnion id ⊆ S.erase x := biUnion_subset.2 fun P hP => (mem_filter.1 hP).2
      have hUle4 : (Gx.biUnion id).card ≤ 4 := by
        have hlt : (Gx.biUnion id).card < (S.erase x).card := card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨hUsub, fun h => hxnB (h ▸ hUmem)⟩)
        rw [card_erase_of_mem hxS, hSc] at hlt; omega
      have hGxle6 : Gx.card ≤ 6 := (card_le_card fun P hP =>
        mem_powersetCard.2 ⟨subset_biUnion_of_mem id hP,
            (mem_filter.1 (mem_filter.1 hP).1).2⟩).trans
        (by rw [card_powersetCard]; exact Nat.choose_le_choose 2 hUle4)
      omega
    have hge6 : 6 ≤ (B.filter (·.card = 5)).card := by
      have hsub : S.image (S.erase ·) ⊆ B.filter (·.card = 5) := fun Y hY => by
        obtain ⟨x, hxS, rfl⟩ := mem_image.1 hY
        exact mem_filter.2 ⟨hall x hxS, by rw [card_erase_of_mem hxS, hSc]⟩
      calc
        6 = S.card := hSc.symm
        _ = (S.image (S.erase ·)).card := by
          rw [card_image_of_injOn]; intro x hx y _ hxy; dsimp only at hxy; by_contra hne
          have : x ∈ S.erase y := mem_erase.2 ⟨hne, hx⟩
          rw [← hxy] at this; exact (mem_erase.1 this).1 rfl
        _ ≤ (B.filter (·.card = 5)).card := card_le_card hsub
    have hle6 : (B.filter (·.card = 5)).card ≤ 6 := (card_le_card fun X hX =>
      mem_powersetCard.2 ⟨mem_powerset.1 (hBsub (mem_filter.1 hX).1), (mem_filter.1 hX).2⟩).trans
      (by rw [card_powersetCard, hSc]; decide)
    omega

/-- Structural level-counting bounds on a union-closed subfamily `B ⊆ P(S)` (`|S| = 6`) closed
under three 4-sets `A₁, A₂, A₃` sharing `{a, b, c}`. -/
private theorem lemma33_core_bounds {S A₁ A₂ A₃ : Finset ℕ} {a b c d e f : ℕ}
    (hS : S = {a, b, c, d, e, f}) (hSc : S.card = 6)
    (hA1 : A₁ = {a, b, c, d}) (hA2 : A₂ = {a, b, c, e}) (hA3 : A₃ = {a, b, c, f})
    {B : Finset (Finset ℕ)} (hBsub : B ⊆ S.powerset) (hBuc : UnionClosed B)
    (hcl1 : ∀ X ∈ B, X ∪ A₁ ∈ B) (hcl2 : ∀ X ∈ B, X ∪ A₂ ∈ B) (hcl3 : ∀ X ∈ B, X ∪ A₃ ∈ B) :
    let p := fun i => (B.filter (·.card = i)).card
    0 ≤ -11 * (p 1 : ℤ) - 5 * (p 2 : ℤ) + (p 3 : ℤ) + 7 * (p 4 : ℤ) + 13 * (p 5 : ℤ) + 19 ∧
    0 ≤ -7 * (p 1 : ℤ) - (p 2 : ℤ) + 5 * (p 3 : ℤ) + 11 * (p 4 : ℤ) + 17 * (p 5 : ℤ) := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ :=
    pairwise_distinct6 (hS ▸ hSc)
  let p := fun i => (B.filter (·.card = i)).card
  have h2p2 : 2 * p 2 ≤ p 3 + 10 := by
    have h := level_succ_bound hBsub hBuc (k := 2) (by omega)
    rw [hSc] at h
    change (6 - 2) * p 2 ≤ 2 * p 3 + Nat.choose 6 3 at h
    rw [show Nat.choose 6 3 = 20 by rfl] at h; omega
  have h5_of_notMem : ∀ z ∈ ({d, e, f} : Finset ℕ), (∃ X ∈ B, z ∉ X) → S.erase z ∈ B := by
    intro z hz ⟨X, hXB, hzX⟩
    have hXS : X ⊆ S := mem_powerset.1 (hBsub hXB)
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with hz | hz | hz
    · rw [hz] at hzX ⊢
      have hU : X ∪ A₂ ∪ A₃ = S.erase d := by
        ext x; simp only [mem_union, mem_erase, hS, hA2, hA3, mem_insert, mem_singleton]
        constructor
        · rintro ((hx | hx) | hx)
          · exact ⟨fun h => hzX (h ▸ hx), by have := hXS hx; rw [hS] at this; simpa using this⟩
          · rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨had, by simp⟩
            · exact ⟨hbd, by simp⟩
            · exact ⟨hcd, by simp⟩
            · exact ⟨hde.symm, by simp⟩
          · rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨had, by simp⟩
            · exact ⟨hbd, by simp⟩
            · exact ⟨hcd, by simp⟩
            · exact ⟨hdf.symm, by simp⟩
        · rintro ⟨hxd, hx⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact absurd rfl hxd
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      exact hU ▸ hcl3 _ (hcl2 X hXB)
    · rw [hz] at hzX ⊢
      have hU : X ∪ A₁ ∪ A₃ = S.erase e := by
        ext x; simp only [mem_union, mem_erase, hS, hA1, hA3, mem_insert, mem_singleton]
        constructor
        · rintro ((hx | hx) | hx)
          · exact ⟨fun h => hzX (h ▸ hx), by have := hXS hx; rw [hS] at this; simpa using this⟩
          · rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨hae, by simp⟩
            · exact ⟨hbe, by simp⟩
            · exact ⟨hce, by simp⟩
            · exact ⟨hde, by simp⟩
          · rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨hae, by simp⟩
            · exact ⟨hbe, by simp⟩
            · exact ⟨hce, by simp⟩
            · exact ⟨hef.symm, by simp⟩
        · rintro ⟨hxe, hx⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact absurd rfl hxe
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      exact hU ▸ hcl3 _ (hcl1 X hXB)
    · rw [hz] at hzX ⊢
      have hU : X ∪ A₁ ∪ A₂ = S.erase f := by
        ext x; simp only [mem_union, mem_erase, hS, hA1, hA2, mem_insert, mem_singleton]
        constructor
        · rintro ((hx | hx) | hx)
          · exact ⟨fun h => hzX (h ▸ hx), by have := hXS hx; rw [hS] at this; simpa using this⟩
          · rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨haf, by simp⟩
            · exact ⟨hbf, by simp⟩
            · exact ⟨hcf, by simp⟩
            · exact ⟨hdf, by simp⟩
          · rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨haf, by simp⟩
            · exact ⟨hbf, by simp⟩
            · exact ⟨hcf, by simp⟩
            · exact ⟨hef, by simp⟩
        · rintro ⟨hxf, hx⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact absurd rfl hxf
      exact hU ▸ hcl2 _ (hcl1 X hXB)
  have hdefS : ({d, e, f} : Finset ℕ) ⊆ S := by
    rw [hS]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  set M5 := ({d, e, f} : Finset ℕ).filter (fun z => S.erase z ∈ B)
  have hM5le : M5.card ≤ p 5 := by
    have hsub : M5.image (S.erase ·) ⊆ B.filter (·.card = 5) := fun Y hY => by
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hY; obtain ⟨hzdef, hzB⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨hzB, by rw [card_erase_of_mem (hdefS hzdef), hSc]⟩
    calc
      M5.card = (M5.image (S.erase ·)).card := by
        rw [card_image_of_injOn]; intro x hx y _ hxy; dsimp only at hxy; by_contra hne
        have : x ∈ S.erase y := mem_erase.2 ⟨hne, hdefS (mem_filter.1 hx).1⟩
        rw [← hxy] at this; exact (mem_erase.1 this).1 rfl
      _ ≤ p 5 := card_le_card hsub
  set Forced := ({d, e, f} : Finset ℕ) \ M5
  have hForced_sub : ∀ X ∈ B, Forced ⊆ X := fun X hX z hz => by
    obtain ⟨hzdef, hznM5⟩ := mem_sdiff.1 hz
    by_contra hzX; exact hznM5 (mem_filter.2 ⟨hzdef, h5_of_notMem z hzdef ⟨X, hX, hzX⟩⟩)
  have hForced_card : Forced.card + M5.card = 3 := by
    have h3 : ({d, e, f} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp [hde, hdf]), card_pair hef]
    have hM5sub : M5 ⊆ {d, e, f} := filter_subset _ _
    have hle3 : M5.card ≤ 3 := (card_le_card hM5sub).trans h3.le
    change (({d, e, f} : Finset ℕ) \ M5).card + M5.card = 3
    rw [card_sdiff, inter_eq_left.2 hM5sub, h3]; omega
  have hp5_0 : p 5 = 0 → p 1 = 0 ∧ p 2 = 0 := fun h0 => by
    have hF3 : Forced.card = 3 := by omega
    have hle : ∀ X ∈ B, 3 ≤ X.card := fun X hX => hF3 ▸ card_le_card (hForced_sub X hX)
    exact ⟨card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
      have := hle X (mem_filter.1 hX).1; have := (mem_filter.1 hX).2; omega),
      card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
      have := hle X (mem_filter.1 hX).1; have := (mem_filter.1 hX).2; omega)⟩
  have hp5_1 : p 5 = 1 → p 1 = 0 ∧ p 2 ≤ 1 := fun h1 => by
    have hF2 : 2 ≤ Forced.card := by omega
    have hle : ∀ X ∈ B, 2 ≤ X.card := fun X hX => hF2.trans (card_le_card (hForced_sub X hX))
    refine ⟨card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
      have := hle X (mem_filter.1 hX).1; have := (mem_filter.1 hX).2; omega), ?_⟩
    have hsub : B.filter (·.card = 2) ⊆ {Forced} := fun X hX => mem_singleton.2
      (eq_of_subset_of_card_le (hForced_sub X (mem_filter.1 hX).1)
        (by have := (mem_filter.1 hX).2; omega)).symm
    exact (card_le_card hsub).trans (by simp)
  have hp5_2 : p 5 = 2 → p 1 ≤ 1 ∧ p 2 ≤ 5 := fun h2 => by
    obtain ⟨z, hzF⟩ := card_pos.1 (by omega : 0 < Forced.card)
    have hzS : z ∈ S := hdefS (mem_sdiff.1 hzF).1
    refine ⟨(card_le_card (fun X hX => mem_singleton.2 (eq_of_subset_of_card_le
      (singleton_subset_iff.2 (hForced_sub X (mem_filter.1 hX).1 hzF))
      (by simp [(mem_filter.1 hX).2])).symm : B.filter (·.card = 1) ⊆ {{z}})).trans (by simp), ?_⟩
    have hsub : B.filter (·.card = 2) ⊆ (S.erase z).image (fun y => ({z, y} : Finset ℕ)) :=
      fun X hX => by
      obtain ⟨hXB, hXc⟩ := mem_filter.1 hX
      have hzX := hForced_sub X hXB hzF
      obtain ⟨y, hy⟩ := card_eq_one.1 (by rw [card_erase_of_mem hzX, hXc] : (X.erase z).card = 1)
      have hyM : y ∈ X.erase z := hy ▸ mem_singleton_self y
      exact mem_image.2 ⟨y, mem_erase.2 ⟨(mem_erase.1 hyM).1,
        mem_powerset.1 (hBsub hXB) (mem_erase.1 hyM).2⟩, by rw [← hy, insert_erase hzX]⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem hzS, hSc]))
  obtain ⟨h5_of_p2_ge11, h6_of_p2_ge12⟩ := card_five_of_pairs_in_six hSc hBsub hBuc
  set Sing := S.filter (fun x => ({x} : Finset ℕ) ∈ B)
  have hSing_card : Sing.card = p 1 := by
    have hbij : B.filter (·.card = 1) = Sing.image (fun x => ({x} : Finset ℕ)) := by
      ext X; simp only [Sing, mem_filter, mem_image]
      exact ⟨fun ⟨hXB, hXc⟩ => let ⟨x, hx⟩ := card_eq_one.1 hXc;
          ⟨x, ⟨mem_powerset.1 (hBsub hXB) (hx ▸ mem_singleton_self x), hx ▸ hXB⟩, hx.symm⟩,
        fun ⟨x, ⟨_, hxB⟩, hx⟩ => ⟨hx ▸ hxB, hx ▸ card_singleton x⟩⟩
    dsimp only [p]; rw [hbij, card_image_of_injective _ singleton_injective]
  have hsub_sing : ∀ T ⊆ Sing, T.Nonempty → T ∈ B := fun T hT hTne => by
    have hEq : T = (T.image (fun x => ({x} : Finset ℕ))).biUnion id := by ext x; simp
    rw [hEq]
    exact biUnion_id_mem hBuc (fun X hX => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hX; exact (mem_filter.1 (hT hx)).2) (hTne.image _)
  have hchoose_sing : ∀ k, 1 ≤ k → Sing.card.choose k ≤ p k := fun k hk => by
    have hsub : Sing.powersetCard k ⊆ B.filter (·.card = k) := fun T hT => by
      obtain ⟨hTS, hTc⟩ := mem_powersetCard.1 hT
      exact mem_filter.2 ⟨hsub_sing T hTS (card_pos.1 (by omega)), hTc⟩
    exact (card_powersetCard k Sing).symm ▸ card_le_card hsub
  have hp1le6 : p 1 ≤ 6 := hSing_card ▸ (card_le_card (filter_subset _ _)).trans hSc.le
  have hA12 : A₁ ≠ A₂ := fun h => by
    have : d ∈ A₂ := h ▸ (by rw [hA1]; simp)
    rw [hA2] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h' | h' | h'
    · exact had h'.symm
    · exact hbd h'.symm
    · exact hcd h'.symm
    · exact hde h'
  have hA13 : A₁ ≠ A₃ := fun h => by
    have : d ∈ A₃ := h ▸ (by rw [hA1]; simp)
    rw [hA3] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h' | h' | h'
    · exact had h'.symm
    · exact hbd h'.symm
    · exact hcd h'.symm
    · exact hdf h'
  have hA23 : A₂ ≠ A₃ := fun h => by
    have : e ∈ A₃ := h ▸ (by rw [hA2]; simp)
    rw [hA3] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h' | h' | h'
    · exact hae h'.symm
    · exact hbe h'.symm
    · exact hce h'.symm
    · exact hef h'
  have hA_distinct : ({A₁, A₂, A₃} : Finset (Finset ℕ)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hA12, hA13]), card_pair hA23]
  have hA_card : A₁.card = 4 ∧ A₂.card = 4 ∧ A₃.card = 4 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hA1, card_insert_of_notMem (by simp [hab, hac, had]),
        card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
    · rw [hA2, card_insert_of_notMem (by simp [hab, hac, hae]),
        card_insert_of_notMem (by simp [hbc, hbe]), card_pair hce]
    · rw [hA3, card_insert_of_notMem (by simp [hab, hac, haf]),
        card_insert_of_notMem (by simp [hbc, hbf]), card_pair hcf]
  have hA_of_abc : ∀ x ∈ ({a, b, c} : Finset ℕ), ({x} : Finset ℕ) ∈ B →
      A₁ ∈ B ∧ A₂ ∈ B ∧ A₃ ∈ B := fun x hx hxB => by
    simp only [mem_insert, mem_singleton] at hx
    have h1 : ({x} : Finset ℕ) ∪ A₁ = A₁ := union_eq_right.2 (singleton_subset_iff.2 (by
      rw [hA1]; rcases hx with rfl | rfl | rfl <;> simp))
    have h2 : ({x} : Finset ℕ) ∪ A₂ = A₂ := union_eq_right.2 (singleton_subset_iff.2 (by
      rw [hA2]; rcases hx with rfl | rfl | rfl <;> simp))
    have h3 : ({x} : Finset ℕ) ∪ A₃ = A₃ := union_eq_right.2 (singleton_subset_iff.2 (by
      rw [hA3]; rcases hx with rfl | rfl | rfl <;> simp))
    exact ⟨h1 ▸ hcl1 _ hxB, h2 ▸ hcl2 _ hxB, h3 ▸ hcl3 _ hxB⟩
  have hS_not_abc : ∀ x ∈ S, x ∉ ({a, b, c} : Finset ℕ) → x ∈ ({d, e, f} : Finset ℕ) :=
    fun x hxS hxnabc => by
      rw [hS] at hxS; simp only [mem_insert, mem_singleton] at hxS
      rcases hxS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp) hxnabc
      · exact absurd (by simp) hxnabc
      · exact absurd (by simp) hxnabc
      · simp
      · simp
      · simp
  have habc_disj_def : ∀ x ∈ ({a, b, c} : Finset ℕ), ∀ z ∈ ({d, e, f} : Finset ℕ), z ≠ x :=
    fun x hx z hz hzx => by
      subst hzx; simp only [mem_insert, mem_singleton] at hx hz
      rcases hx with rfl | rfl | rfl <;> rcases hz with h | h | h
      · exact had h
      · exact hae h
      · exact haf h
      · exact hbd h
      · exact hbe h
      · exact hbf h
      · exact hcd h
      · exact hce h
      · exact hcf h
  have hp4_ge_p1_le3 : p 1 ≤ 3 → p 1 ≤ p 4 := fun hle3 => by
    by_cases habc : ∃ x ∈ Sing, x ∈ ({a, b, c} : Finset ℕ)
    · obtain ⟨x, hxS, hxabc⟩ := habc
      obtain ⟨h1, h2, h3⟩ := hA_of_abc x hxabc (mem_filter.1 hxS).2
      have hsub : ({A₁, A₂, A₃} : Finset (Finset ℕ)) ⊆ B.filter (·.card = 4) := fun X hX => by
        simp only [mem_insert, mem_singleton] at hX
        rcases hX with rfl | rfl | rfl
        · exact mem_filter.2 ⟨h1, hA_card.1⟩
        · exact mem_filter.2 ⟨h2, hA_card.2.1⟩
        · exact mem_filter.2 ⟨h3, hA_card.2.2⟩
      exact hle3.trans (hA_distinct ▸ card_le_card hsub)
    · push Not at habc
      have hsub_def : Sing ⊆ {d, e, f} := fun x hx =>
        hS_not_abc x (mem_filter.1 hx).1 (habc x hx)
      let fA : ℕ → Finset ℕ := fun x => if x = d then A₁ else if x = e then A₂ else A₃
      have hfA_mem : ∀ x ∈ Sing, fA x ∈ B.filter (·.card = 4) := fun x hx => by
        have hxB := (mem_filter.1 hx).2; have hxdef := hsub_def hx
        simp only [mem_insert, mem_singleton] at hxdef
        rcases hxdef with hx' | hx' | hx'
        · rw [hx'] at hxB ⊢
          exact mem_filter.2 ⟨by simp [fA]; exact (union_eq_right.2 (by rw [hA1]; simp) :
            ({d} : Finset ℕ) ∪ A₁ = A₁) ▸ hcl1 _ hxB, by simp [fA, hA_card.1]⟩
        · rw [hx'] at hxB ⊢
          exact mem_filter.2 ⟨by simp [fA, hde.symm]; exact (union_eq_right.2 (by rw [hA2]; simp) :
            ({e} : Finset ℕ) ∪ A₂ = A₂) ▸ hcl2 _ hxB, by simp [fA, hde.symm, hA_card.2.1]⟩
        · rw [hx'] at hxB ⊢
          exact mem_filter.2 ⟨by simp [fA, hdf.symm, hef.symm]; exact (union_eq_right.2
            (by rw [hA3]; simp) : ({f} : Finset ℕ) ∪ A₃ = A₃) ▸ hcl3 _ hxB,
            by simp [fA, hdf.symm, hef.symm, hA_card.2.2]⟩
      have hfA_inj : Set.InjOn fA Sing := fun x hx y hy hxy => by
        have hxd := hsub_def hx; have hyd := hsub_def hy
        simp only [mem_insert, mem_singleton] at hxd hyd
        rcases hxd with rfl | rfl | rfl <;> rcases hyd with rfl | rfl | rfl <;>
          simp [fA, hde.symm, hdf.symm, hef.symm] at hxy ⊢
        · exact absurd hxy hA12
        · exact absurd hxy hA13
        · exact absurd hxy.symm hA12
        · exact absurd hxy hA23
        · exact absurd hxy.symm hA13
        · exact absurd hxy.symm hA23
      calc
        p 1 = Sing.card := hSing_card.symm
        _ = (Sing.image fA).card := (card_image_of_injOn hfA_inj).symm
        _ ≤ p 4 := card_le_card (image_subset_iff.2 hfA_mem)
  have hp1_4 : p 1 = 4 → 6 ≤ p 2 ∧ 4 ≤ p 3 ∧ 3 ≤ p 4 ∧ 3 ≤ p 5 ∧ (7 ≤ p 2 → 4 ≤ p 4) := fun h4 => by
    have hSc4 : Sing.card = 4 := by omega
    have h2 : 6 ≤ p 2 := (by decide : 6 ≤ Nat.choose 4 2).trans (hSc4 ▸ hchoose_sing 2 (by omega))
    have h3 : 4 ≤ p 3 := (by decide : 4 ≤ Nat.choose 4 3).trans (hSc4 ▸ hchoose_sing 3 (by omega))
    have habc : ∃ x ∈ Sing, x ∈ ({a, b, c} : Finset ℕ) := by
      by_contra hno; push Not at hno
      have hsub : Sing ⊆ {d, e, f} := fun x hx =>
        hS_not_abc x (mem_filter.1 hx).1 (hno x hx)
      have hle3 : Sing.card ≤ 3 := (card_le_card hsub).trans
        (by rw [card_insert_of_notMem (by simp [hde, hdf]), card_pair hef])
      omega
    obtain ⟨x0, hx0S, hx0abc⟩ := habc
    obtain ⟨h1B, h2B, h3B⟩ := hA_of_abc x0 hx0abc (mem_filter.1 hx0S).2
    have hAsub4 : ({A₁, A₂, A₃} : Finset (Finset ℕ)) ⊆ B.filter (·.card = 4) := fun X hX => by
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact mem_filter.2 ⟨h1B, hA_card.1⟩
      · exact mem_filter.2 ⟨h2B, hA_card.2.1⟩
      · exact mem_filter.2 ⟨h3B, hA_card.2.2⟩
    have hp4_3 : 3 ≤ p 4 := hA_distinct ▸ card_le_card hAsub4
    have hp5_3 : 3 ≤ p 5 := by
      have hsub : ({d, e, f} : Finset ℕ) ⊆ M5 := fun z hz => mem_filter.2 ⟨hz,
        h5_of_notMem z hz ⟨{x0}, (mem_filter.1 hx0S).2, fun h =>
          habc_disj_def x0 hx0abc z hz (mem_singleton.1 h)⟩⟩
      exact ((by rw [card_insert_of_notMem (by simp [hde, hdf]), card_pair hef] :
        3 ≤ ({d, e, f} : Finset ℕ).card).trans (card_le_card hsub)).trans hM5le
    refine ⟨h2, h3, hp4_3, hp5_3, fun hp2_7 => ?_⟩
    by_cases hSingA : Sing ∈ ({A₁, A₂, A₃} : Finset (Finset ℕ))
    · have hexP : ∃ P ∈ B.filter (·.card = 2), ¬ P ⊆ Sing := by
        by_contra hno; push Not at hno
        have hle6 : p 2 ≤ 6 := (card_le_card fun P hP =>
          mem_powersetCard.2 ⟨hno P hP, (mem_filter.1 hP).2⟩).trans
          (by rw [card_powersetCard, hSc4]; decide)
        omega
      obtain ⟨P, hP2, hPnS⟩ := hexP
      obtain ⟨hPB, hPc⟩ := mem_filter.1 hP2
      have hPS : P ⊆ S := mem_powerset.1 (hBsub hPB)
      obtain ⟨y, hyP, hynSing⟩ : ∃ y ∈ P, y ∉ Sing := by
        by_contra hno; push Not at hno; exact hPnS hno
      have hQof : ∀ z0 ∈ Sing, z0 ∈ ({d, e, f} : Finset ℕ) → y ∈ ({d, e, f} : Finset ℕ) →
          y ≠ z0 → ∃ Q ∈ B.filter (·.card = 4), Q ∉ ({A₁, A₂, A₃} : Finset (Finset ℕ)) := by
        intro z0 hz0S hz0def hydef hyz
        have hPinter : (P ∩ Sing).card ≤ 1 := by
          have hlt : (P ∩ Sing).card < P.card := card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨inter_subset_left, fun h => hynSing (mem_inter.1 (h ▸ hyP)).2⟩)
          omega
        have hSdiff : 3 ≤ (Sing \ P).card := by rw [card_sdiff]; omega
        obtain ⟨R, hRsub, hRc, hz0R⟩ : ∃ R ⊆ Sing \ P, R.card = 2 ∧ (z0 ∈ P ∨ z0 ∈ R) := by
          by_cases hz0P : z0 ∈ P
          · obtain ⟨R, hRs, hRc⟩ := exists_subset_card_eq (by omega : 2 ≤ (Sing \ P).card)
            exact ⟨R, hRs, hRc, Or.inl hz0P⟩
          · have hz0m : z0 ∈ Sing \ P := mem_sdiff.2 ⟨hz0S, hz0P⟩
            obtain ⟨u, hu⟩ := card_pos.1 (by rw [card_erase_of_mem hz0m]; omega : 0 <
                ((Sing \ P).erase z0).card)
            refine ⟨{z0, u}, fun t ht => ?_, card_pair (mem_erase.1 hu).1.symm, Or.inr (by simp)⟩
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl; exact hz0m; exact mem_of_mem_erase hu
        have hQmem : P ∪ R ∈ B := hBuc P hPB R (hsub_sing R (hRsub.trans sdiff_subset) (card_pos.1
            (by omega)))
        have hQ4 : (P ∪ R).card = 4 := by
          rw [card_union_of_disjoint (disjoint_sdiff.mono_right hRsub), hPc, hRc]
        refine ⟨P ∪ R, mem_filter.2 ⟨hQmem, hQ4⟩, fun hA => ?_⟩
        have hyQ : y ∈ P ∪ R := mem_union_left R hyP
        have hz0Q : z0 ∈ P ∪ R := hz0R.elim (mem_union_left R) (mem_union_right P)
        have h1def : ∀ u ∈ ({d, e, f} : Finset ℕ), ∀ v ∈ ({d, e, f} : Finset ℕ), u ≠ v →
            ∀ w ∈ ({d, e, f} : Finset ℕ), ¬ (u ∈ ({a, b, c, w} : Finset ℕ) ∧ v ∈ ({a, b, c,
                w} : Finset ℕ)) :=
          fun u hu v hv huv w _ ⟨hu4, hv4⟩ => by
            have huw : u = w := by
              simp only [mem_insert, mem_singleton] at hu4
              rcases hu4 with h | h | h | h
              · exact absurd h (habc_disj_def a (by simp) u hu)
              · exact absurd h (habc_disj_def b (by simp) u hu)
              · exact absurd h (habc_disj_def c (by simp) u hu)
              · exact h
            have hvw : v = w := by
              simp only [mem_insert, mem_singleton] at hv4
              rcases hv4 with h | h | h | h
              · exact absurd h (habc_disj_def a (by simp) v hv)
              · exact absurd h (habc_disj_def b (by simp) v hv)
              · exact absurd h (habc_disj_def c (by simp) v hv)
              · exact h
            exact huv (huw.trans hvw.symm)
        simp only [mem_insert, mem_singleton] at hA
        rcases hA with h | h | h
        · rw [h, hA1] at hyQ hz0Q; exact h1def y hydef z0 hz0def hyz d (by simp) ⟨hyQ, hz0Q⟩
        · rw [h, hA2] at hyQ hz0Q; exact h1def y hydef z0 hz0def hyz e (by simp) ⟨hyQ, hz0Q⟩
        · rw [h, hA3] at hyQ hz0Q; exact h1def y hydef z0 hz0def hyz f (by simp) ⟨hyQ, hz0Q⟩
      have hexQ : ∃ Q ∈ B.filter (·.card = 4), Q ∉ ({A₁, A₂, A₃} : Finset (Finset ℕ)) := by
        simp only [mem_insert, mem_singleton] at hSingA
        rcases hSingA with h | h | h
        · have hydef : y ∈ ({d, e, f} : Finset ℕ) :=
            hS_not_abc y (hPS hyP) fun habc' => hynSing (by
              rw [h, hA1]; simp only [mem_insert, mem_singleton] at habc'
              rcases habc' with rfl | rfl | rfl <;> simp)
          exact hQof d (by rw [h, hA1]; simp) (by simp) hydef
            (fun heq => hynSing (by rw [h, hA1, heq]; simp))
        · have hydef : y ∈ ({d, e, f} : Finset ℕ) :=
            hS_not_abc y (hPS hyP) fun habc' => hynSing (by
              rw [h, hA2]; simp only [mem_insert, mem_singleton] at habc'
              rcases habc' with rfl | rfl | rfl <;> simp)
          exact hQof e (by rw [h, hA2]; simp) (by simp) hydef
            (fun heq => hynSing (by rw [h, hA2, heq]; simp))
        · have hydef : y ∈ ({d, e, f} : Finset ℕ) :=
            hS_not_abc y (hPS hyP) fun habc' => hynSing (by
              rw [h, hA3]; simp only [mem_insert, mem_singleton] at habc'
              rcases habc' with rfl | rfl | rfl <;> simp)
          exact hQof f (by rw [h, hA3]; simp) (by simp) hydef
            (fun heq => hynSing (by rw [h, hA3, heq]; simp))
      obtain ⟨Q, hQ4, hQnA⟩ := hexQ
      exact (by rw [card_insert_of_notMem hQnA, hA_distinct] :
        4 ≤ (insert Q ({A₁, A₂, A₃} : Finset (Finset ℕ))).card).trans (card_le_card
            (insert_subset hQ4 hAsub4))
    · have hSingB : Sing ∈ B.filter (·.card = 4) :=
        mem_filter.2 ⟨hsub_sing Sing subset_rfl (card_pos.1 (by omega)), hSc4⟩
      exact (by rw [card_insert_of_notMem hSingA, hA_distinct] :
        4 ≤ (insert Sing ({A₁, A₂, A₃} : Finset (Finset ℕ))).card).trans (card_le_card
            (insert_subset hSingB hAsub4))
  have hp1_5 : p 1 = 5 → 10 ≤ p 2 ∧ 10 ≤ p 3 ∧ 6 ≤ p 4 ∧ 3 ≤ p 5 := fun h5 => by
    have hSc5 : Sing.card = 5 := by omega
    have h2 : 10 ≤ p 2 := (by decide : 10 ≤ Nat.choose 5 2).trans (hSc5 ▸ hchoose_sing 2 (by omega))
    have h3 : 10 ≤ p 3 := (by decide : 10 ≤ Nat.choose 5 3).trans (hSc5 ▸ hchoose_sing 3 (by omega))
    obtain ⟨x0, hx0⟩ := card_eq_one.1 (by rw [card_sdiff, inter_eq_left.2 (filter_subset _ _), hSc,
        hSc5] : (S \ Sing).card = 1)
    have hx0S : x0 ∈ S := (mem_sdiff.1 (hx0 ▸ mem_singleton_self x0)).1
    have hx0n : x0 ∉ Sing := (mem_sdiff.1 (hx0 ▸ mem_singleton_self x0)).2
    have habc : ∃ x ∈ Sing, x ∈ ({a, b, c} : Finset ℕ) := by
      by_contra hno; push Not at hno
      have hsub : Sing ⊆ {d, e, f} := fun x hx =>
        hS_not_abc x (mem_filter.1 hx).1 (hno x hx)
      have := (card_le_card hsub).trans (by rw [card_insert_of_notMem (by simp [hde, hdf]),
          card_pair hef])
      omega
    obtain ⟨x1, hx1S, hx1abc⟩ := habc
    obtain ⟨h1B, h2B, h3B⟩ := hA_of_abc x1 hx1abc (mem_filter.1 hx1S).2
    have hp5_3 : 3 ≤ p 5 := by
      have hsub : ({d, e, f} : Finset ℕ) ⊆ M5 := fun z hz => mem_filter.2 ⟨hz,
        h5_of_notMem z hz ⟨{x1}, (mem_filter.1 hx1S).2, fun h =>
          habc_disj_def x1 hx1abc z hz (mem_singleton.1 h)⟩⟩
      exact ((by rw [card_insert_of_notMem (by simp [hde, hdf]), card_pair hef] :
        3 ≤ ({d, e, f} : Finset ℕ).card).trans (card_le_card hsub)).trans hM5le
    have hexAi : ∃ A ∈ B.filter (·.card = 4), x0 ∈ A := by
      rw [hS] at hx0S; simp only [mem_insert, mem_singleton] at hx0S
      rcases hx0S with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨A₁, mem_filter.2 ⟨h1B, hA_card.1⟩, by rw [hA1]; simp⟩
      · exact ⟨A₁, mem_filter.2 ⟨h1B, hA_card.1⟩, by rw [hA1]; simp⟩
      · exact ⟨A₁, mem_filter.2 ⟨h1B, hA_card.1⟩, by rw [hA1]; simp⟩
      · exact ⟨A₁, mem_filter.2 ⟨h1B, hA_card.1⟩, by rw [hA1]; simp⟩
      · exact ⟨A₂, mem_filter.2 ⟨h2B, hA_card.2.1⟩, by rw [hA2]; simp⟩
      · exact ⟨A₃, mem_filter.2 ⟨h3B, hA_card.2.2⟩, by rw [hA3]; simp⟩
    obtain ⟨A, hA4, hx0A⟩ := hexAi
    have hAn : A ∉ Sing.powersetCard 4 := fun h => hx0n ((mem_powersetCard.1 h).1 hx0A)
    have hsub4 : insert A (Sing.powersetCard 4) ⊆ B.filter (·.card = 4) :=
      insert_subset hA4 fun T hT =>
      mem_filter.2 ⟨hsub_sing T (mem_powersetCard.1 hT).1
        (card_pos.1 (by rw [(mem_powersetCard.1 hT).2]; omega)), (mem_powersetCard.1 hT).2⟩
    exact ⟨h2, h3, (by rw [card_insert_of_notMem hAn, card_powersetCard, hSc5]; decide :
      6 ≤ (insert A (Sing.powersetCard 4)).card).trans (card_le_card hsub4), hp5_3⟩
  have hp1_6 : p 1 = 6 → p 2 = 15 ∧ p 3 = 20 ∧ p 4 = 15 ∧ p 5 = 6 := fun h6 => by
    have hSeq : Sing = S := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hpeq : ∀ k, 1 ≤ k → p k = S.card.choose k := fun k hk => by
      have hEq : B.filter (·.card = k) = S.powersetCard k := by
        ext T; simp only [mem_filter, mem_powersetCard]
        exact ⟨fun ⟨hTB, hTc⟩ => ⟨mem_powerset.1 (hBsub hTB), hTc⟩,
          fun ⟨hTS, hTc⟩ => ⟨hsub_sing T (hSeq ▸ hTS) (card_pos.1 (by omega)), hTc⟩⟩
      dsimp only [p]; rw [hEq, card_powersetCard]
    exact ⟨by rw [hpeq 2 (by omega), hSc]; rfl, by rw [hpeq 3 (by omega), hSc]; rfl,
      by rw [hpeq 4 (by omega), hSc]; rfl, by rw [hpeq 5 (by omega), hSc]; rfl⟩
  have hp2le15 : p 2 ≤ 15 := (card_le_card fun X hX =>
    mem_powersetCard.2 ⟨mem_powerset.1 (hBsub (mem_filter.1 hX).1), (mem_filter.1 hX).2⟩).trans
    (by rw [card_powersetCard, hSc]; decide)
  rcases (show p 1 ≤ 3 ∨ p 1 = 4 ∨ p 1 = 5 ∨ p 1 = 6 by omega) with h | h | h | h
  · have := hp4_ge_p1_le3 h
    rcases (show p 5 = 0 ∨ p 5 = 1 ∨ p 5 = 2 ∨ 3 ≤ p 5 by omega) with h5c | h5c | h5c | h5c
    · have := hp5_0 h5c; dsimp only [p] at *; omega
    · have := hp5_1 h5c; dsimp only [p] at *; omega
    · have := hp5_2 h5c; dsimp only [p] at *; omega
    · rcases (show p 2 ≤ 10 ∨ p 2 = 11 ∨ 12 ≤ p 2 by omega) with h2c | h2c | h2c
      · dsimp only [p] at *; omega
      · have := h5_of_p2_ge11 (by dsimp only [p] at *; omega); dsimp only [p] at *; omega
      · have := h6_of_p2_ge12 h2c; dsimp only [p] at *; omega
  · obtain ⟨_, _, _, _, h47⟩ := hp1_4 h
    rcases (show p 2 ≤ 6 ∨ (7 ≤ p 2 ∧ p 2 ≤ 10) ∨ p 2 = 11 ∨ 12 ≤ p 2 by omega) with
      h2c | h2c | h2c | h2c
    · dsimp only [p] at *; omega
    · have := h47 h2c.1; dsimp only [p] at *; omega
    · have := h47 (by omega); have := h5_of_p2_ge11 (by dsimp only [p] at *; omega)
      dsimp only [p] at *; omega
    · have := h47 (by omega); have := h6_of_p2_ge12 h2c; dsimp only [p] at *; omega
  · obtain ⟨_, _, _, _⟩ := hp1_5 h
    rcases (show p 2 ≤ 10 ∨ p 2 = 11 ∨ 12 ≤ p 2 by omega) with h2c | h2c | h2c
    · dsimp only [p] at *; omega
    · have := h5_of_p2_ge11 (by dsimp only [p] at *; omega); dsimp only [p] at *; omega
    · have := h6_of_p2_ge12 h2c; dsimp only [p] at *; omega
  · obtain ⟨_, _, _, _⟩ := hp1_6 h; dsimp only [p] at *; omega

/-- Helper for Lemma 3.3 `k = 0`: `p 3 = 4 ⇒ p 5 ≥ 6`. -/
private theorem lemma33_k0_p5_of_p3 (ctx : BM11Ctx) {S : Finset ℕ} (hS : S.card = 6)
    (hp3_4 : ((slice ctx.F S ∅).filter (·.card = 3)).card = 4) :
    6 ≤ ((slice ctx.F S ∅).filter (·.card = 5)).card := by
  set sl := slice ctx.F S ∅
  set B3 := sl.filter (·.card = 3)
  have hd0 : Disjoint (∅ : Finset ℕ) S := disjoint_empty_left S
  have hdeg2 : ∀ x ∈ S, (B3.filter (x ∈ ·)).card ≤ 2 := fun x _ => by
    by_contra hgt
    obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (by omega : 3 ≤ (B3.filter (x ∈ ·)).card)
    obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := card_eq_three.1 hTc
    have hX := mem_filter.1 (hTs (by simp : X ∈ ({X, Y, Z} : Finset (Finset ℕ))))
    have hY := mem_filter.1 (hTs (by simp : Y ∈ ({X, Y, Z} : Finset (Finset ℕ))))
    have hZ := mem_filter.1 (hTs (by simp : Z ∈ ({X, Y, Z} : Finset (Finset ℕ))))
    exact ctx.no_three_triples_common
      (by simpa using ((mem_slice_iff_union hd0).1 (mem_filter.1 hX.1).1).2)
      (by simpa using ((mem_slice_iff_union hd0).1 (mem_filter.1 hY.1).1).2)
      (by simpa using ((mem_slice_iff_union hd0).1 (mem_filter.1 hZ.1).1).2) hXY hXZ hYZ
      (mem_filter.1 hX.1).2 (mem_filter.1 hY.1).2 (mem_filter.1 hZ.1).2 hX.2 hY.2 hZ.2
  have hsumDeg : ∑ x ∈ S, (B3.filter (x ∈ ·)).card = 12 := by
    have hswap : ∑ x ∈ S, (B3.filter (x ∈ ·)).card = ∑ X ∈ B3, (S.filter (· ∈ X)).card := by
      simp only [card_filter]; exact Finset.sum_comm
    rw [hswap]
    have h3c : ∀ X ∈ B3, (S.filter (· ∈ X)).card = 3 := fun X hX => by
      have hXS := ((mem_slice_iff_union hd0).1 (mem_filter.1 hX).1).1
      have : S.filter (· ∈ X) = X := by ext t; simp only [mem_filter]; exact ⟨And.right,
          fun h => ⟨hXS h, h⟩⟩
      rw [this, (mem_filter.1 hX).2]
    rw [sum_congr rfl h3c, sum_const, smul_eq_mul, hp3_4]
  have hdegEq : ∀ x ∈ S, (B3.filter (x ∈ ·)).card = 2 := fun x hxS => by
    by_contra hne
    have hlt : (B3.filter (x ∈ ·)).card ≤ 1 := by have := hdeg2 x hxS; omega
    have hsumLt : ∑ y ∈ S, (B3.filter (y ∈ ·)).card ≤ 11 := by
      rw [← insert_erase hxS, sum_insert (notMem_erase x S)]
      have hr : ∑ y ∈ S.erase x, (B3.filter (y ∈ ·)).card ≤ 10 :=
        (sum_le_sum fun y hy => hdeg2 y (mem_of_mem_erase hy)).trans
          (by rw [sum_const, smul_eq_mul, card_erase_of_mem hxS, hS])
      omega
    omega
  have hall5 : ∀ x ∈ S, S.erase x ∈ sl := fun x hxS => by
    have h2av : (B3.filter (fun X => ¬ x ∈ X)).card = 2 := by
      have := card_filter_add_not B3 (x ∈ ·); have := hdegEq x hxS; omega
    obtain ⟨X, Y, hXY, hEq⟩ := card_eq_two.1 h2av
    have hXm := mem_filter.1 (hEq.symm ▸ (by simp : X ∈ ({X, Y} : Finset (Finset ℕ))))
    have hYm := mem_filter.1 (hEq.symm ▸ (by simp : Y ∈ ({X, Y} : Finset (Finset ℕ))))
    obtain ⟨hXS, hXF0⟩ := (mem_slice_iff_union hd0).1 (mem_filter.1 hXm.1).1
    obtain ⟨hYS, hYF0⟩ := (mem_slice_iff_union hd0).1 (mem_filter.1 hYm.1).1
    have hi := ctx.card_inter_triples_le_one (by simpa using hXF0) (by simpa using hYF0)
      hXY (mem_filter.1 hXm.1).2 (mem_filter.1 hYm.1).2
    have hXsub : X ⊆ S.erase x := fun y hy => mem_erase.2 ⟨fun h => hXm.2 (h ▸ hy), hXS hy⟩
    have hYsub : Y ⊆ S.erase x := fun y hy => mem_erase.2 ⟨fun h => hYm.2 (h ▸ hy), hYS hy⟩
    have hu5 : X ∪ Y = S.erase x := eq_of_subset_of_card_le (union_subset hXsub hYsub) (by
      have := card_union_add_card_inter X Y; have := (mem_filter.1 hXm.1).2
      have := (mem_filter.1 hYm.1).2; rw [card_erase_of_mem hxS, hS]; omega)
    exact hu5 ▸ slice_unionClosed ctx.closed S ∅ X (mem_filter.1 hXm.1).1 Y (mem_filter.1 hYm.1).1
  have hsub : S.image (S.erase ·) ⊆ sl.filter (·.card = 5) := fun Y hY => by
    obtain ⟨x, hxS, rfl⟩ := mem_image.1 hY
    exact mem_filter.2 ⟨hall5 x hxS, by rw [card_erase_of_mem hxS, hS]⟩
  calc
    6 = S.card := hS.symm
    _ = (S.image (S.erase ·)).card := by
      rw [card_image_of_injOn]; intro x hx y _ hxy; dsimp only at hxy; by_contra hne
      have : x ∈ S.erase y := mem_erase.2 ⟨hne, hx⟩
      rw [← hxy] at this; exact (mem_erase.1 this).1 rfl
    _ ≤ (sl.filter (·.card = 5)).card := card_le_card hsub

/-- Helper for Lemma 3.3 `k = 2`: level-sum inequality `-13 p1 - 7 p2 - p3 + 5 p4 + 11 p5 + 17 ≥ 0`.
-/
private theorem lemma33_k2_nonneg (ctx : BM11Ctx) {a b c d e f : ℕ}
    (hS : ({a, b, c, d, e, f} : Finset ℕ).card = 6)
    (h1 : ({a, b, c, d} : Finset ℕ) ∈ ctx.F) (h2 : ({a, b, c, e} : Finset ℕ) ∈ ctx.F)
    (h3 : ({a, b, c, f} : Finset ℕ) ∈ ctx.F)
    {K : Finset ℕ} (hKdS : Disjoint K ({a, b, c, d, e, f} : Finset ℕ)) (hc : K.card = 2)
    (h5_of_avoid : ∀ z ∈ ({d, e, f} : Finset ℕ),
      (∃ X ∈ slice ctx.F {a, b, c, d, e, f} K, z ∉ X) →
        ({a, b, c, d, e, f} : Finset ℕ).erase z ∈ slice ctx.F {a, b, c, d, e, f} K) :
    let sl := slice ctx.F {a, b, c, d, e, f} K
    let p := fun i => (sl.filter (·.card = i)).card
    0 ≤ -13 * (p 1 : ℤ) - 7 * (p 2 : ℤ) - (p 3 : ℤ) + 5 * (p 4 : ℤ) + 11 * (p 5 : ℤ) + 17 := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ :=
    pairwise_distinct6 hS
  set S : Finset ℕ := {a, b, c, d, e, f}
  set A₁ : Finset ℕ := {a, b, c, d}; set A₂ : Finset ℕ := {a, b, c, e}
  set A₃ : Finset ℕ := {a, b, c, f}
  have hA1S : A₁ ⊆ S := fun x hx => by
    simp only [A₁, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [S]
  have hA2S : A₂ ⊆ S := fun x hx => by
    simp only [A₂, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [S]
  have hA3S : A₃ ⊆ S := fun x hx => by
    simp only [A₃, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [S]
  have hdefS : ({d, e, f} : Finset ℕ) ⊆ S := fun x hx => by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> simp [S]
  set sl := slice ctx.F S K
  let p := fun i => (sl.filter (·.card = i)).card
  have hslSub : sl ⊆ S.powerset := slice_subset_powerset ctx.F S K
  have hslUC : UnionClosed sl := slice_unionClosed ctx.closed S K
  have hp1le1 : p 1 ≤ 1 := ctx.slice_one_le_one_of_k2 hKdS hc
  have hp3_le : p 3 ≤ p 4 + 5 := by
    have h := level_succ_bound hslSub hslUC (k := 3) (by omega)
    rw [hS] at h; change (6 - 3) * p 3 ≤ 3 * p 4 + Nat.choose 6 4 at h
    rw [show Nat.choose 6 4 = 15 by rfl] at h; omega
  have h3p2 : 3 * p 2 ≤ p 4 + 15 := by
    have hnotri : ∀ L ∈ S.powersetCard 4, ∀ T ⊆ L, T.card = 3 →
        ((T.powersetCard 2).filter (· ∈ sl)).card ≤ 2 := fun L hL T hTL hTc => by
      by_contra hgt
      obtain ⟨H, hHsub, hHc⟩ := exists_subset_card_eq
        (by omega : 3 ≤ ((T.powersetCard 2).filter (· ∈ sl)).card)
      obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := card_eq_three.1 hHc
      have hX := mem_filter.1 (hHsub (by simp : X ∈ ({X, Y, Z} : Finset (Finset ℕ))))
      have hY := mem_filter.1 (hHsub (by simp : Y ∈ ({X, Y, Z} : Finset (Finset ℕ))))
      have hZ := mem_filter.1 (hHsub (by simp : Z ∈ ({X, Y, Z} : Finset (Finset ℕ))))
      have hdT : Disjoint T K := hKdS.symm.mono_left (hTL.trans (mem_powersetCard.1 hL).1)
      have hdX := hdT.mono_left (mem_powersetCard.1 hX.1).1
      have hdY := hdT.mono_left (mem_powersetCard.1 hY.1).1
      have hdZ := hdT.mono_left (mem_powersetCard.1 hZ.1).1
      have hneU : ∀ {P Q}, Disjoint P K → Disjoint Q K → P ≠ Q → P ∪ K ≠ Q ∪ K :=
        fun dP dQ hPQ h => hPQ (by
          have := congrArg (· \ K) h
          simpa [union_sdiff_cancel_right dP, union_sdiff_cancel_right dQ] using this)
      exact ctx.no_three_quads_in_five (S := T ∪ K)
        (by rw [card_union_of_disjoint hdT, hTc, hc])
        ((mem_slice_iff_union hKdS).1 hX.2).2 ((mem_slice_iff_union hKdS).1 hY.2).2
        ((mem_slice_iff_union hKdS).1 hZ.2).2
        (union_subset_union (mem_powersetCard.1 hX.1).1 subset_rfl)
        (union_subset_union (mem_powersetCard.1 hY.1).1 subset_rfl)
        (union_subset_union (mem_powersetCard.1 hZ.1).1 subset_rfl)
        (hneU hdX hdY hXY) (hneU hdX hdZ hXZ) (hneU hdY hdZ hYZ)
        (by rw [card_union_of_disjoint hdX, (mem_powersetCard.1 hX.1).2, hc])
        (by rw [card_union_of_disjoint hdY, (mem_powersetCard.1 hY.1).2, hc])
        (by rw [card_union_of_disjoint hdZ, (mem_powersetCard.1 hZ.1).2, hc])
    have hb := level_bipartite_bound hslSub (k := 2) (l := 4) (u := 4) (v := 2)
      (by omega) (by omega)
      (fun L hL _ => (card_pairs_in_quad_le (mem_powersetCard.1 hL).2 (hnotri L hL)).1)
      (fun L hL hLn => (card_pairs_in_quad_le (mem_powersetCard.1 hL).2 (hnotri L hL)).2 hslUC hLn)
    rw [hS] at hb
    have hc42 : Nat.choose 4 2 = 6 := rfl; have hc64 : Nat.choose 6 4 = 15 := rfl
    have h4le : p 4 ≤ 15 := (card_le_card fun X hX =>
      mem_powersetCard.2 ⟨mem_powerset.1 (hslSub (mem_filter.1 hX).1), (mem_filter.1 hX).2⟩).trans
      (by rw [card_powersetCard, hS]; decide)
    rw [show 6 - 2 = 4 by rfl, show 4 - 2 = 2 by rfl, hc42, hc64] at hb; dsimp only [p] at *; omega
  have hAc : A₁.card = 4 ∧ A₂.card = 4 ∧ A₃.card = 4 :=
    ⟨by rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc,
        hbd]), card_pair hcd],
     by rw [card_insert_of_notMem (by simp [hab, hac, hae]), card_insert_of_notMem (by simp [hbc,
         hbe]), card_pair hce],
     by rw [card_insert_of_notMem (by simp [hab, hac, haf]), card_insert_of_notMem (by simp [hbc,
         hbf]), card_pair hcf]⟩
  by_cases hp5_3 : 3 ≤ p 5
  · by_cases hp2_4 : p 2 ≤ 4
    · dsimp only [p] at *; omega
    · have hp4_1 : 1 ≤ p 4 := by
        have hexP : ∃ P ∈ sl.filter (·.card = 2), ¬ P ⊆ ({d, e, f} : Finset ℕ) := by
          by_contra hno; push Not at hno
          have hle3 : p 2 ≤ 3 := (card_le_card fun P hP =>
            mem_powersetCard.2 ⟨hno P hP, (mem_filter.1 hP).2⟩).trans (by
              rw [card_powersetCard, card_insert_of_notMem (by simp [hde, hdf]), card_pair hef]
              decide)
          omega
        obtain ⟨P, hP2, hPn⟩ := hexP
        obtain ⟨hPsl, hPc⟩ := mem_filter.1 hP2
        have hPS := mem_powerset.1 (hslSub hPsl)
        have hPdef : (P ∩ {d, e, f}).card ≤ 1 := by
          have hlt : (P ∩ {d, e, f}).card < P.card := card_lt_card
            (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left,
                fun h => hPn (h ▸ inter_subset_right)⟩)
          omega
        have hsubA : P ⊆ A₁ ∨ P ⊆ A₂ ∨ P ⊆ A₃ := by
          by_cases hdP : d ∈ P
          · left; intro x hx; have hxS := hPS hx; simp only [S, mem_insert, mem_singleton] at hxS
            rcases hxS with hx' | hx' | hx' | hx' | hx' | hx' <;> rw [hx'] at hx ⊢
            · simp [A₁]
            · simp [A₁]
            · simp [A₁]
            · simp [A₁]
            · exfalso
              have h2c : 2 ≤ (P ∩ {d, e, f}).card :=
                (by rw [card_pair hde] : 2 ≤ ({d, e} : Finset ℕ).card).trans
                (card_le_card fun t ht => by
                  simp only [mem_insert, mem_singleton] at ht
                  rcases ht with rfl | rfl
                  exact mem_inter.2 ⟨hdP, by simp⟩; exact mem_inter.2 ⟨hx, by simp⟩)
              omega
            · exfalso
              have h2c : 2 ≤ (P ∩ {d, e, f}).card :=
                (by rw [card_pair hdf] : 2 ≤ ({d, f} : Finset ℕ).card).trans
                (card_le_card fun t ht => by
                  simp only [mem_insert, mem_singleton] at ht
                  rcases ht with rfl | rfl
                  exact mem_inter.2 ⟨hdP, by simp⟩; exact mem_inter.2 ⟨hx, by simp⟩)
              omega
          · by_cases heP : e ∈ P
            · right; left; intro x hx; have hxS := hPS hx
              simp only [S, mem_insert, mem_singleton] at hxS
              rcases hxS with hx' | hx' | hx' | hx' | hx' | hx' <;> rw [hx'] at hx ⊢
              · simp [A₂]
              · simp [A₂]
              · simp [A₂]
              · exact absurd hx hdP
              · simp [A₂]
              · exfalso
                have h2c : 2 ≤ (P ∩ {d, e, f}).card :=
                  (by rw [card_pair hef] : 2 ≤ ({e, f} : Finset ℕ).card).trans
                  (card_le_card fun t ht => by
                    simp only [mem_insert, mem_singleton] at ht
                    rcases ht with rfl | rfl
                    exact mem_inter.2 ⟨heP, by simp⟩; exact mem_inter.2 ⟨hx, by simp⟩)
                omega
            · right; right; intro x hx; have hxS := hPS hx
              simp only [S, mem_insert, mem_singleton] at hxS
              rcases hxS with hx' | hx' | hx' | hx' | hx' | hx' <;> rw [hx'] at hx ⊢
              · simp [A₃]
              · simp [A₃]
              · simp [A₃]
              · exact absurd hx hdP
              · exact absurd hx heP
              · simp [A₃]
        rcases hsubA with hsub | hsub | hsub
        · have hm : A₁ ∈ sl := by
            simpa [union_eq_right.2 hsub] using slice_closed_with ctx.closed h1 hA1S hPsl
          exact card_pos.2 ⟨A₁, mem_filter.2 ⟨hm, hAc.1⟩⟩
        · have hm : A₂ ∈ sl := by
            simpa [union_eq_right.2 hsub] using slice_closed_with ctx.closed h2 hA2S hPsl
          exact card_pos.2 ⟨A₂, mem_filter.2 ⟨hm, hAc.2.1⟩⟩
        · have hm : A₃ ∈ sl := by
            simpa [union_eq_right.2 hsub] using slice_closed_with ctx.closed h3 hA3S hPsl
          exact card_pos.2 ⟨A₃, mem_filter.2 ⟨hm, hAc.2.2⟩⟩
      have hdiv : 3 * (p 4 / 3) + p 4 % 3 = p 4 := Nat.div_add_mod (p 4) 3
      have hmod : p 4 % 3 ≤ 2 := by omega
      have hq : p 2 ≤ p 4 / 3 + 5 := by dsimp only [p] at *; omega
      dsimp only [p] at *; omega
  · have hexz : ∃ z ∈ ({d, e, f} : Finset ℕ), S.erase z ∉ sl := by
      by_contra hno; push Not at hno
      have hsub : ({d, e, f} : Finset ℕ).image (S.erase ·) ⊆ sl.filter (·.card = 5) :=
        fun Y hY => by
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hY
        exact mem_filter.2 ⟨hno z hz, by rw [card_erase_of_mem (hdefS hz), hS]⟩
      have h3le : 3 ≤ p 5 := by
        calc
          3 = ({d, e, f} : Finset ℕ).card := by
            rw [card_insert_of_notMem (by simp [hde, hdf]), card_pair hef]
          _ = (({d, e, f} : Finset ℕ).image (S.erase ·)).card := by
            rw [card_image_of_injOn]; intro x hx y _ hxy; dsimp only at hxy; by_contra hne
            have : x ∈ S.erase y := mem_erase.2 ⟨hne, hdefS hx⟩
            rw [← hxy] at this; exact (mem_erase.1 this).1 rfl
          _ ≤ p 5 := card_le_card hsub
      omega
    obtain ⟨z, hzdef, hzn5⟩ := hexz
    have hzS : z ∈ S := hdefS hzdef
    have hzAll : ∀ X ∈ sl, z ∈ X := fun X hX => by
      by_contra hnz; exact hzn5 (h5_of_avoid z hzdef ⟨X, hX, hnz⟩)
    by_cases hsmall : p 1 = 0 ∧ p 2 ≤ 1
    · dsimp only [p] at *; omega
    · have hp52 : p 5 = 2 := by
        have hexAvoid : ∀ w ∈ ({d, e, f} : Finset ℕ).erase z, ∃ X ∈ sl, w ∉ X := fun w hw => by
          obtain ⟨hwz, _⟩ := mem_erase.1 hw
          rcases (show p 1 = 1 ∨ 2 ≤ p 2 by dsimp only [p] at *; omega) with h1p | h2p
          · obtain ⟨X, hX⟩ := card_pos.1 (by omega : 0 < p 1)
            obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX
            have hXeq : X = {z} := (eq_of_subset_of_card_le
              (singleton_subset_iff.2 (hzAll X hXsl)) (by simp [hXc])).symm
            exact ⟨X, hXsl, by rw [hXeq]; simp [hwz]⟩
          · obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1 (by omega : 1 < p 2)
            obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX; obtain ⟨hYsl, hYc⟩ := mem_filter.1 hY
            by_cases hwX : w ∈ X
            · have hXeq : X = {z, w} := (eq_of_subset_of_card_le (fun t ht => by
                simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl; exact hzAll X hXsl; exact hwX)
                (by rw [card_pair hwz.symm]; omega)).symm
              refine ⟨Y, hYsl, fun hwY => hXY (hXeq.trans (eq_of_subset_of_card_le (fun t ht => by
                simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl; exact hzAll Y hYsl; exact hwY)
                (by rw [card_pair hwz.symm]; omega)))⟩
            · exact ⟨X, hXsl, hwX⟩
        have hsub : (({d, e, f} : Finset ℕ).erase z).image (S.erase ·) ⊆ sl.filter (·.card = 5) :=
          fun Y hY => by
          obtain ⟨w, hw, rfl⟩ := mem_image.1 hY; have hwdef := (mem_erase.1 hw).2
          exact mem_filter.2 ⟨h5_of_avoid w hwdef (hexAvoid w hw),
              by rw [card_erase_of_mem (hdefS hwdef), hS]⟩
        have hge2 : 2 ≤ p 5 := by
          calc
            2 = (({d, e, f} : Finset ℕ).erase z).card := by
              rw [card_erase_of_mem hzdef, card_insert_of_notMem (by simp [hde, hdf]),
                  card_pair hef]
            _ = ((({d, e, f} : Finset ℕ).erase z).image (S.erase ·)).card := by
              rw [card_image_of_injOn]; intro x hx y _ hxy; dsimp only at hxy; by_contra hne
              have : x ∈ S.erase y := mem_erase.2 ⟨hne, hdefS (mem_erase.1 hx).2⟩
              rw [← hxy] at this; exact (mem_erase.1 this).1 rfl
            _ ≤ p 5 := card_le_card hsub
        omega
      set Yset := (S.erase z).filter (fun y => ({z, y} : Finset ℕ) ∈ sl)
      have hYcard : Yset.card = p 2 := by
        have hbij : sl.filter (·.card = 2) = Yset.image (fun y => ({z, y} : Finset ℕ)) := by
          ext X; simp only [Yset, mem_filter, mem_image]
          constructor
          · rintro ⟨hXsl, hXc⟩; have hzX := hzAll X hXsl
            obtain ⟨y, hy⟩ := card_eq_one.1 (by rw [card_erase_of_mem hzX,
                hXc] : (X.erase z).card = 1)
            have hyM : y ∈ X.erase z := hy ▸ mem_singleton_self y
            have hyS : y ∈ S.erase z := mem_erase.2
              ⟨(mem_erase.1 hyM).1, mem_powerset.1 (hslSub hXsl) (mem_erase.1 hyM).2⟩
            have hXeq : X = {z, y} := by rw [← insert_erase hzX, hy]
            exact ⟨y, ⟨hyS, hXeq ▸ hXsl⟩, hXeq.symm⟩
          · rintro ⟨y, ⟨hyS, hyB⟩, rfl⟩; exact ⟨hyB, card_pair (mem_erase.1 hyS).1.symm⟩
        dsimp only [p]; rw [hbij, card_image_of_injOn]
        intro y1 hy1 y2 _ heq; dsimp only at heq
        have hy1m : y1 ∈ ({z, y2} : Finset ℕ) := heq ▸ (by simp : y1 ∈ ({z, y1} : Finset ℕ))
        rcases mem_insert.1 hy1m with h | h
        · exact absurd h (mem_erase.1 (mem_filter.1 hy1).1).1
        · exact mem_singleton.1 h
      have hp2le5 : p 2 ≤ 5 := hYcard ▸ (card_le_card (filter_subset _ _)).trans
        (by rw [card_erase_of_mem hzS, hS])
      by_cases hp2_3 : p 2 ≤ 3
      · by_cases hp1_0 : p 1 = 0
        · dsimp only [p] at *; omega
        · obtain ⟨X, hX⟩ := card_pos.1 (by omega : 0 < p 1)
          obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX
          have hz1 : ({z} : Finset ℕ) ∈ sl :=
            (eq_of_subset_of_card_le (singleton_subset_iff.2 (hzAll X hXsl)) (by simp [hXc])).symm ▸
              hXsl
          have hp4_1 : 1 ≤ p 4 := by
            simp only [mem_insert, mem_singleton] at hzdef
            rcases hzdef with hz | hz | hz
            · rw [hz] at hz1
              have hm : A₁ ∈ sl := by
                simpa [union_eq_right.2 (by simp [A₁] : ({d} : Finset ℕ) ⊆ A₁)] using
                  slice_closed_with ctx.closed h1 hA1S hz1
              exact card_pos.2 ⟨A₁, mem_filter.2 ⟨hm, hAc.1⟩⟩
            · rw [hz] at hz1
              have hm : A₂ ∈ sl := by
                simpa [union_eq_right.2 (by simp [A₂] : ({e} : Finset ℕ) ⊆ A₂)] using
                  slice_closed_with ctx.closed h2 hA2S hz1
              exact card_pos.2 ⟨A₂, mem_filter.2 ⟨hm, hAc.2.1⟩⟩
            · rw [hz] at hz1
              have hm : A₃ ∈ sl := by
                simpa [union_eq_right.2 (by simp [A₃] : ({f} : Finset ℕ) ⊆ A₃)] using
                  slice_closed_with ctx.closed h3 hA3S hz1
              exact card_pos.2 ⟨A₃, mem_filter.2 ⟨hm, hAc.2.2⟩⟩
          dsimp only [p] at *; omega
      · have hp4_4 : 4 ≤ p 4 := by
          have hsub4 : (Yset.powersetCard 3).image (insert z ·) ⊆ sl.filter (·.card = 4) :=
            fun Q hQ => by
            obtain ⟨T, hT, rfl⟩ := mem_image.1 hQ; obtain ⟨hTY, hTc⟩ := mem_powersetCard.1 hT
            have hznT : z ∉ T := fun hzT => (mem_erase.1 (mem_filter.1 (hTY hzT)).1).1 rfl
            have hTeq : insert z T = (T.image (fun y => ({z, y} : Finset ℕ))).biUnion id := by
              ext x; simp only [mem_insert, mem_biUnion, mem_image, id_eq]
              constructor
              · rintro (hxz | hxT)
                · obtain ⟨y0, hy0⟩ := card_pos.1 (by omega : 0 < T.card)
                  exact ⟨{z, y0}, ⟨y0, hy0, rfl⟩, by rw [hxz]; simp⟩
                · exact ⟨{z, x}, ⟨x, hxT, rfl⟩, by simp⟩
              · rintro ⟨_, ⟨y, hyT, rfl⟩, hxy⟩; simp only [mem_insert, mem_singleton] at hxy
                rcases hxy with rfl | rfl; exact Or.inl rfl; exact Or.inr hyT
            have hmem : insert z T ∈ sl := hTeq ▸ biUnion_id_mem hslUC
              (fun P hP => by obtain ⟨y, hyT,
                  rfl⟩ := mem_image.1 hP; exact (mem_filter.1 (hTY hyT)).2)
              ((card_pos.1 (by omega : 0 < T.card)).image _)
            exact mem_filter.2 ⟨hmem, by rw [card_insert_of_notMem hznT, hTc]⟩
          calc
            4 = Nat.choose 4 3 := rfl
            _ ≤ Yset.card.choose 3 := Nat.choose_le_choose 3 (by omega)
            _ = (Yset.powersetCard 3).card := (card_powersetCard 3 Yset).symm
            _ = ((Yset.powersetCard 3).image (insert z ·)).card := by
              rw [card_image_of_injOn]; intro T1 hT1 T2 hT2 heq; dsimp only at heq
              have hz1 : z ∉ T1 := fun h =>
                (mem_erase.1 (mem_filter.1 ((mem_powersetCard.1 hT1).1 h)).1).1 rfl
              have hz2 : z ∉ T2 := fun h =>
                (mem_erase.1 (mem_filter.1 ((mem_powersetCard.1 hT2).1 h)).1).1 rfl
              have := congrArg (·.erase z) heq
              simpa [erase_insert hz1, erase_insert hz2] using this
            _ ≤ p 4 := card_le_card hsub4
        dsimp only [p] at *; omega

/-- **Bošnjak–Marković Lemma 3.3.** An 11-element counterexample contains no three 4-element sets
sharing 3 common elements. -/
theorem no_three_quads_inter_three (ctx : BM11Ctx) {a b c d e f : ℕ}
    (hS : ({a, b, c, d, e, f} : Finset ℕ).card = 6)
    (h1 : ({a, b, c, d} : Finset ℕ) ∈ ctx.F)
    (h2 : ({a, b, c, e} : Finset ℕ) ∈ ctx.F)
    (h3 : ({a, b, c, f} : Finset ℕ) ∈ ctx.F) : False := by
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ :=
    pairwise_distinct6 hS
  set S : Finset ℕ := {a, b, c, d, e, f}
  set A₁ : Finset ℕ := {a, b, c, d}; set A₂ : Finset ℕ := {a, b, c, e}
  set A₃ : Finset ℕ := {a, b, c, f}
  have hSF : S ∈ ctx.F := by
    have hU : A₁ ∪ A₂ ∪ A₃ = S := by
      ext x; simp only [A₁, A₂, A₃, S, mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ((h | h) | h)
        · rcases h with rfl | rfl | rfl | rfl <;> simp
        · rcases h with rfl | rfl | rfl | rfl <;> simp
        · rcases h with rfl | rfl | rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    exact hU ▸ ctx.closed _ (ctx.closed _ h1 _ h2) _ h3
  have hSU : S ⊆ ground ctx.F := subset_ground hSF
  have hUScard : (ground ctx.F \ S).card = 5 := by
    rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card, hS]
  have hA1S : A₁ ⊆ S := fun x hx => by
    simp only [A₁, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [S]
  have hA2S : A₂ ⊆ S := fun x hx => by
    simp only [A₂, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [S]
  have hA3S : A₃ ⊆ S := fun x hx => by
    simp only [A₃, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [S]
  have hdefS : ({d, e, f} : Finset ℕ) ⊆ S := fun x hx => by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> simp [S]
  let w : ℕ → ℕ := fun x => if x ∈ S then 3 else 1
  have htotW : ∑ x ∈ ground ctx.F, w x = 23 := by
    rw [← union_sdiff_of_subset hSU, sum_union disjoint_sdiff]
    have h1s : ∑ x ∈ S, w x = 18 := by
      have hw3 : ∀ x ∈ S, w x = 3 := fun x hx => by simp [w, hx]
      rw [sum_congr rfl hw3, sum_const, smul_eq_mul, hS]
    have h2s : ∑ x ∈ ground ctx.F \ S, w x = 5 := by
      have hw1 : ∀ x ∈ ground ctx.F \ S, w x = 1 := fun x hx => by simp [w, (mem_sdiff.1 hx).2]
      rw [sum_congr rfl hw1, sum_const, smul_eq_mul, hUScard]
    omega
  have hshareLevels : ∀ {K}, K ⊆ ground ctx.F \ S →
      let p := fun i => ((slice ctx.F S K).filter (·.card = i)).card
      ctx.sliceShare S w K =
        (p 0 : ℤ) * (2 * (K.card : ℤ) - 23) + (p 1 : ℤ) * (2 * (K.card : ℤ) - 17) +
        (p 2 : ℤ) * (2 * (K.card : ℤ) - 11) + (p 3 : ℤ) * (2 * (K.card : ℤ) - 5) +
        (p 4 : ℤ) * (2 * (K.card : ℤ) + 1) + (p 5 : ℤ) * (2 * (K.card : ℤ) + 7) +
        (p 6 : ℤ) * (2 * (K.card : ℤ) + 13) := by
    intro K hK; dsimp only; rw [ctx.sliceShare_eq_sum hSU w hK]
    have hterm : ∀ X ∈ slice ctx.F S K,
        (2 * ∑ x ∈ X, (w x : ℤ) + 2 * ∑ x ∈ K, (w x : ℤ) - ∑ x ∈ ground ctx.F, (w x : ℤ)) =
          6 * (X.card : ℤ) + 2 * (K.card : ℤ) - 23 := fun X hX => by
      have hXS := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
      have hXw : ∑ x ∈ X, (w x : ℤ) = 3 * (X.card : ℤ) := by
        have h3 : ∀ x ∈ X, (w x : ℤ) = 3 := fun x hx => by simp [w, hXS hx]
        rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]; ring
      have hKw : ∑ x ∈ K, (w x : ℤ) = (K.card : ℤ) := by
        have h1 : ∀ x ∈ K, (w x : ℤ) = 1 := fun x hx => by simp [w, (mem_sdiff.1 (hK hx)).2]
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
      have hUw : ∑ x ∈ ground ctx.F, (w x : ℤ) = 23 := by rw [← Nat.cast_sum, htotW]; rfl
      rw [hXw, hKw, hUw]; ring
    rw [sum_congr rfl hterm]
    have hlt : ∀ X ∈ slice ctx.F S K, X.card ∈ range 7 := fun X hX =>
      mem_range.2 (by have := card_le_card (mem_powerset.1
          (slice_subset_powerset ctx.F S K hX)); omega)
    rw [← sum_fiberwise_of_maps_to hlt]
    have hfib : ∀ i ∈ range 7, ∑ X ∈ (slice ctx.F S K).filter (·.card = i),
        (6 * (X.card : ℤ) + 2 * (K.card : ℤ) - 23) =
        (((slice ctx.F S K).filter (·.card = i)).card : ℤ) * (6 * (i : ℤ) + 2 * (K.card : ℤ) -
            23) :=
      fun i _ => by rw [sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2], sum_const,
          nsmul_eq_mul]
    rw [sum_congr rfl hfib]; simp only [sum_range_succ, sum_range_zero, zero_add]; push_cast; ring
  have h5_of_avoid : ∀ {K} (z : ℕ), z ∈ ({d, e, f} : Finset ℕ) →
      (∃ X ∈ slice ctx.F S K, z ∉ X) → S.erase z ∈ slice ctx.F S K :=
        fun {K} z hz ⟨X, hX, hzX⟩ => by
    have hXS := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with hz | hz | hz
    · rw [hz] at hzX ⊢
      have hU : X ∪ A₂ ∪ A₃ = S.erase d := by
        ext x; simp only [mem_union, mem_erase, S, A₂, A₃, mem_insert, mem_singleton]
        constructor
        · rintro ((hx | hx) | hx)
          · exact ⟨fun h => hzX (h ▸ hx), by have := hXS hx; simpa [S] using this⟩
          · rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨had, by simp⟩
            · exact ⟨hbd, by simp⟩
            · exact ⟨hcd, by simp⟩
            · exact ⟨hde.symm, by simp⟩
          · rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨had, by simp⟩
            · exact ⟨hbd, by simp⟩
            · exact ⟨hcd, by simp⟩
            · exact ⟨hdf.symm, by simp⟩
        · rintro ⟨hxd, hx⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact absurd rfl hxd
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      exact hU ▸ slice_closed_with ctx.closed h3 hA3S (slice_closed_with ctx.closed h2 hA2S hX)
    · rw [hz] at hzX ⊢
      have hU : X ∪ A₁ ∪ A₃ = S.erase e := by
        ext x; simp only [mem_union, mem_erase, S, A₁, A₃, mem_insert, mem_singleton]
        constructor
        · rintro ((hx | hx) | hx)
          · exact ⟨fun h => hzX (h ▸ hx), by have := hXS hx; simpa [S] using this⟩
          · rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨hae, by simp⟩
            · exact ⟨hbe, by simp⟩
            · exact ⟨hce, by simp⟩
            · exact ⟨hde, by simp⟩
          · rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨hae, by simp⟩
            · exact ⟨hbe, by simp⟩
            · exact ⟨hce, by simp⟩
            · exact ⟨hef.symm, by simp⟩
        · rintro ⟨hxe, hx⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact absurd rfl hxe
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      exact hU ▸ slice_closed_with ctx.closed h3 hA3S (slice_closed_with ctx.closed h1 hA1S hX)
    · rw [hz] at hzX ⊢
      have hU : X ∪ A₁ ∪ A₂ = S.erase f := by
        ext x; simp only [mem_union, mem_erase, S, A₁, A₂, mem_insert, mem_singleton]
        constructor
        · rintro ((hx | hx) | hx)
          · exact ⟨fun h => hzX (h ▸ hx), by have := hXS hx; simpa [S] using this⟩
          · rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨haf, by simp⟩
            · exact ⟨hbf, by simp⟩
            · exact ⟨hcf, by simp⟩
            · exact ⟨hdf, by simp⟩
          · rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨haf, by simp⟩
            · exact ⟨hbf, by simp⟩
            · exact ⟨hcf, by simp⟩
            · exact ⟨hef, by simp⟩
        · rintro ⟨hxf, hx⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact absurd rfl hxf
      exact hU ▸ slice_closed_with ctx.closed h2 hA2S (slice_closed_with ctx.closed h1 hA1S hX)
  have hp6_eq : ∀ {K}, K ∈ ctx.F.image (· \ S) → ((slice ctx.F S K).filter (·.card = 6)).card = 1 :=
    fun {K} hKB => by
      have hEq : (slice ctx.F S K).filter (·.card = 6) = {S} := by
        ext X; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hX, hXc⟩ => eq_of_subset_of_card_le
          (mem_powerset.1 (slice_subset_powerset ctx.F S K hX)) (by omega),
          fun h => by rw [h]; exact ⟨ctx.slice_top_mem hKB hSF, hS⟩⟩
      rw [hEq, card_singleton]
  have hp45_of_0 : ∀ {K}, ∅ ∈ slice ctx.F S K →
      3 ≤ ((slice ctx.F S K).filter (·.card = 4)).card ∧
      3 ≤ ((slice ctx.F S K).filter (·.card = 5)).card := by
    intro K h0
    have h1m : A₁ ∈ slice ctx.F S K := by simpa using slice_closed_with ctx.closed h1 hA1S h0
    have h2m : A₂ ∈ slice ctx.F S K := by simpa using slice_closed_with ctx.closed h2 hA2S h0
    have h3m : A₃ ∈ slice ctx.F S K := by simpa using slice_closed_with ctx.closed h3 hA3S h0
    have h12n : A₁ ≠ A₂ := fun h => by
      have : d ∈ A₂ := h ▸ (by simp [A₁]); simp only [A₂, mem_insert, mem_singleton] at this
      rcases this with h' | h' | h' | h'
      · exact had h'.symm
      · exact hbd h'.symm
      · exact hcd h'.symm
      · exact hde h'
    have h13n : A₁ ≠ A₃ := fun h => by
      have : d ∈ A₃ := h ▸ (by simp [A₁]); simp only [A₃, mem_insert, mem_singleton] at this
      rcases this with h' | h' | h' | h'
      · exact had h'.symm
      · exact hbd h'.symm
      · exact hcd h'.symm
      · exact hdf h'
    have h23n : A₂ ≠ A₃ := fun h => by
      have : e ∈ A₃ := h ▸ (by simp [A₂]); simp only [A₃, mem_insert, mem_singleton] at this
      rcases this with h' | h' | h' | h'
      · exact hae h'.symm
      · exact hbe h'.symm
      · exact hce h'.symm
      · exact hef h'
    have hsub4 : ({A₁, A₂, A₃} : Finset (Finset ℕ)) ⊆ (slice ctx.F S K).filter (·.card = 4) :=
      fun X hX => by
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact mem_filter.2 ⟨h1m, by rw [card_insert_of_notMem (by simp [hab, hac, had]),
          card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]⟩
      · exact mem_filter.2 ⟨h2m, by rw [card_insert_of_notMem (by simp [hab, hac, hae]),
          card_insert_of_notMem (by simp [hbc, hbe]), card_pair hce]⟩
      · exact mem_filter.2 ⟨h3m, by rw [card_insert_of_notMem (by simp [hab, hac, haf]),
          card_insert_of_notMem (by simp [hbc, hbf]), card_pair hcf]⟩
    have hsub5 : ({S.erase d, S.erase e, S.erase f} : Finset (Finset ℕ)) ⊆
        (slice ctx.F S K).filter (·.card = 5) := fun X hX => by
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact mem_filter.2 ⟨h5_of_avoid d (by simp) ⟨∅, h0, notMem_empty d⟩,
          by rw [card_erase_of_mem (by simp [S]), hS]⟩
      · exact mem_filter.2 ⟨h5_of_avoid e (by simp) ⟨∅, h0, notMem_empty e⟩,
          by rw [card_erase_of_mem (by simp [S]), hS]⟩
      · exact mem_filter.2 ⟨h5_of_avoid f (by simp) ⟨∅, h0, notMem_empty f⟩,
          by rw [card_erase_of_mem (by simp [S]), hS]⟩
    have h5ne : ∀ x y : ℕ, x ∈ S → y ∈ S → x ≠ y → S.erase x ≠ S.erase y :=
      fun x y hx _ hxy heq => by
      have : x ∈ S.erase y := mem_erase.2 ⟨hxy, hx⟩
      rw [← heq] at this; exact (mem_erase.1 this).1 rfl
    exact ⟨(by rw [card_insert_of_notMem (by simp [h12n, h13n]), card_pair h23n] :
        3 ≤ ({A₁, A₂, A₃} : Finset (Finset ℕ)).card).trans (card_le_card hsub4),
      (by rw [card_insert_of_notMem (by simp [h5ne d e (by simp [S]) (by simp [S]) hde,
          h5ne d f (by simp [S]) (by simp [S]) hdf]),
          card_pair (h5ne e f (by simp [S]) (by simp [S]) hef)] :
        3 ≤ ({S.erase d, S.erase e, S.erase f} : Finset (Finset ℕ)).card).trans
          (card_le_card hsub5)⟩
  have hk0 : -1 ≤ ctx.sliceShare S w ∅ := by
    rw [hshareLevels (empty_subset _)]
    set sl := slice ctx.F S ∅
    have hd0 : Disjoint (∅ : Finset ℕ) S := disjoint_empty_left S
    have h0m : ∅ ∈ sl := (mem_slice_iff_union hd0).2 ⟨empty_subset S, by simpa using ctx.empty_mem⟩
    have hp0 : (sl.filter (·.card = 0)).card = 1 := by
      have : sl.filter (·.card = 0) = {∅} := by
        ext X; simp only [mem_filter, card_eq_zero, mem_singleton]
        exact ⟨And.right, fun h => ⟨h ▸ h0m, h⟩⟩
      rw [this, card_singleton]
    have hp1 : (sl.filter (·.card = 1)).card = 0 :=
      card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX =>
      ctx.no_card_one (by simpa using ((mem_slice_iff_union hd0).1 (mem_filter.1 hX).1).2)
        (mem_filter.1 hX).2)
    have hp2 : (sl.filter (·.card = 2)).card = 0 :=
      card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX =>
      ctx.no_card_two (by simpa using ((mem_slice_iff_union hd0).1 (mem_filter.1 hX).1).2)
        (mem_filter.1 hX).2)
    have hp6 := hp6_eq (ctx.empty_mem_bases S)
    obtain ⟨hp4, hp5⟩ := hp45_of_0 h0m
    have hp3le4 : (sl.filter (·.card = 3)).card ≤ 4 := (card_le_card fun X hX => by
      obtain ⟨hXS, hXF⟩ := (mem_slice_iff_union hd0).1 (mem_filter.1 hX).1
      exact mem_filter.2 ⟨by simpa using hXF, hXS, (mem_filter.1 hX).2⟩).trans
      (ctx.card_triples_sub_le_four (by omega))
    by_cases hp3_4 : (sl.filter (·.card = 3)).card = 4
    · have hp5_6 := ctx.lemma33_k0_p5_of_p3 hS hp3_4
      dsimp only; rw [hp6]; simp only [card_empty, Nat.cast_zero, hp0, hp1, hp2, hp3_4]
      dsimp only [sl] at *; omega
    · dsimp only; rw [hp6]; simp only [card_empty, Nat.cast_zero, hp0, hp1, hp2]
      dsimp only [sl] at *; omega
  have hk_ge : ∀ K ∈ ctx.F.image (· \ S),
      (K.card = 1 ∨ K.card = 2 ∨ K.card = 4 → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 3 → K ∉ ctx.F → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 3 → K ∈ ctx.F → -17 ≤ ctx.sliceShare S w K) ∧
      (K.card = 5 → K ∉ ctx.F → 23 ≤ ctx.sliceShare S w K) ∧
      (K.card = 5 → K ∈ ctx.F → 47 ≤ ctx.sliceShare S w K) := by
    intro K hKB
    have hKsub : K ⊆ ground ctx.F \ S := ctx.base_subset_sdiff hKB
    have hKdS : Disjoint K S := disjoint_sdiff.symm.mono_left hKsub
    set sl := slice ctx.F S K
    let p := fun i => (sl.filter (·.card = i)).card
    have hslSub : sl ⊆ S.powerset := slice_subset_powerset ctx.F S K
    have hslUC : UnionClosed sl := slice_unionClosed ctx.closed S K
    have hp6 : p 6 = 1 := hp6_eq hKB
    have hp3_le : p 3 ≤ p 4 + 5 := by
      have h := level_succ_bound hslSub hslUC (k := 3) (by omega)
      rw [hS] at h; change (6 - 3) * p 3 ≤ 3 * p 4 + Nat.choose 6 4 at h
      rw [show Nat.choose 6 4 = 15 by rfl] at h; omega
    have h2p2 : 2 * p 2 ≤ p 3 + 10 := by
      have h := level_succ_bound hslSub hslUC (k := 2) (by omega)
      rw [hS] at h; change (6 - 2) * p 2 ≤ 2 * p 3 + Nat.choose 6 3 at h
      rw [show Nat.choose 6 3 = 20 by rfl] at h; omega
    have hcore :
        0 ≤ -11 * (p 1 : ℤ) - 5 * (p 2 : ℤ) + (p 3 : ℤ) + 7 * (p 4 : ℤ) + 13 * (p 5 : ℤ) + 19 ∧
        0 ≤ -7 * (p 1 : ℤ) - (p 2 : ℤ) + 5 * (p 3 : ℤ) + 11 * (p 4 : ℤ) + 17 * (p 5 : ℤ) :=
      lemma33_core_bounds rfl hS rfl rfl rfl hslSub hslUC
        (fun _ hX => slice_closed_with ctx.closed h1 hA1S hX)
        (fun _ hX => slice_closed_with ctx.closed h2 hA2S hX)
        (fun _ hX => slice_closed_with ctx.closed h3 hA3S hX)
    have hp0_iff : ∅ ∈ sl ↔ K ∈ ctx.F := by rw [mem_slice_iff_union hKdS]; simp
    have hp0_eq : (K ∉ ctx.F → p 0 = 0) ∧ (K ∈ ctx.F → p 0 = 1) :=
      ⟨fun hnF => card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX =>
        hnF (hp0_iff.1 (card_eq_zero.1 (mem_filter.1 hX).2 ▸ (mem_filter.1 hX).1))),
       fun hF => by
         have hEq : sl.filter (·.card = 0) = {∅} := by
           ext X; simp only [mem_filter, card_eq_zero, mem_singleton]
           exact ⟨And.right, fun h => ⟨h ▸ hp0_iff.2 hF, h⟩⟩
         dsimp only [p]; rw [hEq, card_singleton]⟩
    have hsh : ctx.sliceShare S w K =
        (p 0 : ℤ) * (2 * (K.card : ℤ) - 23) + (p 1 : ℤ) * (2 * (K.card : ℤ) - 17) +
        (p 2 : ℤ) * (2 * (K.card : ℤ) - 11) + (p 3 : ℤ) * (2 * (K.card : ℤ) - 5) +
        (p 4 : ℤ) * (2 * (K.card : ℤ) + 1) + (p 5 : ℤ) * (2 * (K.card : ℤ) + 7) +
        (p 6 : ℤ) * (2 * (K.card : ℤ) + 13) := hshareLevels hKsub
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (hc | hc | hc)
      · rw [hsh, hc, hp6]
        have hp0 : p 0 = 0 := hp0_eq.1 fun hF => ctx.no_card_one hF hc
        have hp1 : p 1 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          exact ctx.no_card_two hXKF
            (by rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), (mem_filter.1 hX).2, hc]))
        have hB2disj := ctx.slice_two_pairwiseDisjoint_of_k1 hKdS hc
        have hp2le3 : p 2 ≤ 3 := by
          have hsum2 : ∑ X ∈ sl.filter (·.card = 2), X.card ≤ S.card :=
            sum_card_le_of_pairwiseDisjoint hB2disj fun X hX =>
              mem_powerset.1 (hslSub (mem_filter.1 hX).1)
          have hl : ∑ X ∈ sl.filter (·.card = 2), X.card = 2 * p 2 := by
            rw [sum_congr rfl fun X hX => (mem_filter.1 hX).2, sum_const, smul_eq_mul, mul_comm]
          omega
        have hp2_le_p5 : p 2 ≤ p 5 := by
          rcases (show p 2 = 0 ∨ p 2 = 1 ∨ 2 ≤ p 2 by omega) with h0 | h1p | h2p
          · omega
          · obtain ⟨X, hX⟩ := card_pos.1 (by omega : 0 < p 2)
            obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX
            have hexz : ∃ z ∈ ({d, e, f} : Finset ℕ), z ∉ X := by
              by_contra hno; push Not at hno
              have := (by rw [card_insert_of_notMem (by simp [hde, hdf]), card_pair hef] :
                3 ≤ ({d, e, f} : Finset ℕ).card).trans (card_le_card hno); omega
            obtain ⟨z, hzdef, hzX⟩ := hexz
            have h5m : S.erase z ∈ sl.filter (·.card = 5) :=
              mem_filter.2 ⟨h5_of_avoid z hzdef ⟨X, hXsl, hzX⟩,
                  by rw [card_erase_of_mem (hdefS hzdef), hS]⟩
            have := card_pos.2 ⟨S.erase z, h5m⟩; dsimp only [p] at *; omega
          · obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1 (by omega : 1 < p 2)
            have hd : Disjoint X Y := hB2disj hX hY hXY
            have hsub : ({d, e, f} : Finset ℕ).image (S.erase ·) ⊆ sl.filter (·.card = 5) :=
              fun Z hZ => by
              obtain ⟨z, hz, rfl⟩ := mem_image.1 hZ
              have hnot : z ∉ X ∨ z ∉ Y := by
                by_contra h; push Not at h; exact disjoint_left.1 hd h.1 h.2
              exact mem_filter.2 ⟨hnot.elim (fun h => h5_of_avoid z hz ⟨X, (mem_filter.1 hX).1, h⟩)
                (fun h => h5_of_avoid z hz ⟨Y, (mem_filter.1 hY).1, h⟩), by
                  rw [card_erase_of_mem (hdefS hz), hS]⟩
            have h3le : 3 ≤ p 5 := by
              calc
                3 = ({d, e, f} : Finset ℕ).card := by
                  rw [card_insert_of_notMem (by simp [hde, hdf]), card_pair hef]
                _ = (({d, e, f} : Finset ℕ).image (S.erase ·)).card := by
                  rw [card_image_of_injOn]; intro x hx y _ hxy; dsimp only at hxy; by_contra hne
                  have : x ∈ S.erase y := mem_erase.2 ⟨hne, hdefS hx⟩
                  rw [← hxy] at this; exact (mem_erase.1 this).1 rfl
                _ ≤ p 5 := card_le_card hsub
            omega
        rw [hp0, hp1]; dsimp only [p] at *; omega
      · rw [hsh, hc, hp6, hp0_eq.1 fun hF => ctx.no_card_two hF hc]
        have := ctx.lemma33_k2_nonneg hS h1 h2 h3 hKdS hc fun z hz h => h5_of_avoid z hz h
        dsimp only [sl, p, S] at *; omega
      · rw [hsh, hc, hp6]
        by_cases hKF : K ∈ ctx.F
        · obtain ⟨hp4, hp5⟩ := hp45_of_0 (hp0_iff.2 hKF)
          have hp1le6 : p 1 ≤ 6 := (card_le_card fun X hX =>
            mem_powersetCard.2 ⟨mem_powerset.1 (hslSub (mem_filter.1 hX).1),
                (mem_filter.1 hX).2⟩).trans
            (by rw [card_powersetCard, hS]; decide)
          rw [hp0_eq.2 hKF]; dsimp only [sl, p] at *; omega
        · rw [hp0_eq.1 hKF]; dsimp only [sl, p] at *; omega
    · intro hc hnF; rw [hsh, hc, hp6, hp0_eq.1 hnF]; dsimp only [sl, p] at *; omega
    · intro hc hF; rw [hsh, hc, hp6, hp0_eq.2 hF]; dsimp only [sl, p] at *; omega
    · intro hc hnF; rw [hsh, hc, hp6, hp0_eq.1 hnF]; dsimp only [sl, p] at *; omega
    · intro hc hF
      rw [hsh, hc, hp6, hp0_eq.2 hF]
      obtain ⟨hp4, hp5⟩ := hp45_of_0 (hp0_iff.2 hF)
      have hp1le6 : p 1 ≤ 6 := (card_le_card fun X hX =>
        mem_powersetCard.2 ⟨mem_powerset.1 (hslSub (mem_filter.1 hX).1), (mem_filter.1 hX).2⟩).trans
        (by rw [card_powersetCard, hS]; decide)
      dsimp only [sl, p] at *; omega
  set U := ground ctx.F
  set G := ctx.F.filter (fun K => K ⊆ U \ S ∧ K.card = 3)
  have hGle2 : G.card ≤ 2 := by
    by_contra hgt
    obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (by omega : 3 ≤ G.card)
    obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := card_eq_three.1 hTc
    have hX := mem_filter.1 (hTs (by simp : X ∈ ({X, Y, Z} : Finset (Finset ℕ))))
    have hY := mem_filter.1 (hTs (by simp : Y ∈ ({X, Y, Z} : Finset (Finset ℕ))))
    have hZ := mem_filter.1 (hTs (by simp : Z ∈ ({X, Y, Z} : Finset (Finset ℕ))))
    exact ctx.no_three_triples_in_five hUScard hX.1 hY.1 hZ.1 hX.2.1 hY.2.1 hZ.2.1
      hXY hXZ hYZ hX.2.2 hY.2.2 hZ.2.2
  have hGsub : ∀ K ∈ G, K ∈ ctx.F.image (· \ S) ∧ K ≠ ∅ ∧ K ≠ U \ S := fun K hK => by
    obtain ⟨hKF, hKsub, hKc⟩ := mem_filter.1 hK
    exact ⟨mem_image.2 ⟨K, hKF, sdiff_eq_left.2 (disjoint_sdiff.symm.mono_left hKsub)⟩,
      fun h => by rw [h] at hKc; simp at hKc, fun h => by rw [h, hUScard] at hKc; omega⟩
  have hnonbad : ∀ K ∈ ctx.F.image (· \ S), K ≠ ∅ → K ≠ U \ S → K ∉ G →
      0 ≤ ctx.sliceShare S w K := by
    intro K hKB hne0 hneT hnG
    have hKsub : K ⊆ U \ S := ctx.base_subset_sdiff hKB
    have hKpos : 0 < K.card := card_pos.2 (nonempty_iff_ne_empty.2 hne0)
    have hKlt : K.card < 5 := by
      have hle : K.card ≤ 5 := (card_le_card hKsub).trans hUScard.le
      by_contra hge; exact hneT (eq_of_subset_of_card_le hKsub (by omega))
    have hc := hk_ge K hKB
    rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 by omega) with h | h | h | h
    · exact hc.1 (Or.inl h)
    · exact hc.1 (Or.inr (Or.inl h))
    · exact hc.2.1 h (fun hF => hnG (mem_filter.2 ⟨hF, hKsub, h⟩))
    · exact hc.1 (Or.inr (Or.inr h))
  have hBad : ∀ K ∈ G, -17 ≤ ctx.sliceShare S w K := fun K hK =>
    (hk_ge K (hGsub K hK).1).2.2.1 (mem_filter.1 hK).2.2 (mem_filter.1 hK).1
  have hwt_pos : 0 < ∑ x ∈ U, w x := by rw [htotW]; omega
  by_cases hG1 : G.card ≤ 1
  · have hTop23 : 23 ≤ ctx.sliceShare S w (U \ S) := by
      have hc := hk_ge (U \ S) (ctx.top_mem_bases S)
      by_cases hF : U \ S ∈ ctx.F
      · linarith [hc.2.2.2.2 hUScard hF]
      · exact hc.2.2.2.1 hUScard hF
    have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w G hGsub hk0 hTop23 hBad hnonbad
    exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by omega)
  · have hG2 : G.card = 2 := by omega
    obtain ⟨A, B, hAB, hGeq⟩ := card_eq_two.1 hG2
    have hA := mem_filter.1 (hGeq.symm ▸ (by simp : A ∈ ({A, B} : Finset (Finset ℕ))))
    have hB := mem_filter.1 (hGeq.symm ▸ (by simp : B ∈ ({A, B} : Finset (Finset ℕ))))
    have hi := ctx.card_inter_triples_le_one hA.1 hB.1 hAB hA.2.2 hB.2.2
    have hUeq : A ∪ B = U \ S := eq_of_subset_of_card_le (union_subset hA.2.1 hB.2.1) (by
      have := card_union_add_card_inter A B; omega)
    have hTop47 : 47 ≤ ctx.sliceShare S w (U \ S) :=
      (hk_ge (U \ S) (ctx.top_mem_bases S)).2.2.2.2 hUScard (hUeq ▸ ctx.closed A hA.1 B hB.1)
    have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w G hGsub hk0 hTop47 hBad hnonbad
    exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by omega)

/-! ### 5. Lemma 3.4: no two 4-sets in a 5-set -/

/-- Helper for Lemma 3.4 `k = 2`. -/
private theorem lemma34_k2_nonneg (ctx : BM11Ctx) {S A₁ A₂ K : Finset ℕ} {d e₀ : ℕ}
    (hS : S.card = 5) (hSF : S ∈ ctx.F) (hA₁ : A₁ ∈ ctx.F) (hA₂ : A₂ ∈ ctx.F)
    (hA1S : A₁ ⊆ S) (hA2S : A₂ ⊆ S) (hc₁ : A₁.card = 4) (hc₂ : A₂.card = 4)
    (hde : d ≠ e₀) (hd1 : d ∈ A₁) (he2 : e₀ ∈ A₂)
    (hA1sub : ∀ X ⊆ S, e₀ ∉ X → X ⊆ A₁) (hA2sub : ∀ X ⊆ S, d ∉ X → X ⊆ A₂)
    (hKB : K ∈ ctx.F.image (· \ S)) (hKdS : Disjoint K S) (hc : K.card = 2) :
    0 ≤ ∑ X ∈ slice ctx.F S K, (4 * (X.card : ℤ) + (K.card : ℤ) - 13) := by
  set sl := slice ctx.F S K
  let p := fun i => (sl.filter (·.card = i)).card
  have hslSub : sl ⊆ S.powerset := slice_subset_powerset ctx.F S K
  have hslUC : UnionClosed sl := slice_unionClosed ctx.closed S K
  have hsumLev : ∑ X ∈ sl, (4 * (X.card : ℤ) + (K.card : ℤ) - 13) =
      -11 * (p 0 : ℤ) - 7 * (p 1 : ℤ) - 3 * (p 2 : ℤ) + (p 3 : ℤ) +
        5 * (p 4 : ℤ) + 9 * (p 5 : ℤ) := by
    have hlt : ∀ X ∈ sl, X.card ∈ range 6 := fun X hX =>
      mem_range.2 (by have := card_le_card (mem_powerset.1 (hslSub hX)); omega)
    rw [← sum_fiberwise_of_maps_to hlt]
    have hfib : ∀ i ∈ range 6, ∑ X ∈ sl.filter (·.card = i),
        (4 * (X.card : ℤ) + (K.card : ℤ) - 13) =
        (p i : ℤ) * (4 * (i : ℤ) + (K.card : ℤ) - 13) := fun i _ => by
      rw [sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2], sum_const, nsmul_eq_mul]
    rw [sum_congr rfl hfib, hc]; simp only [sum_range_succ, sum_range_zero, zero_add]; push_cast
    ring
  have hp0 : p 0 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
    obtain ⟨_, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
    exact ctx.no_card_two (by simpa [card_eq_zero.1 (mem_filter.1 hX).2] using hXKF) hc)
  have hp5 : p 5 = 1 := by
    have hEq : sl.filter (·.card = 5) = {S} := by
      ext X; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hX, hXc⟩ => eq_of_subset_of_card_le (mem_powerset.1 (hslSub hX)) (by omega),
        fun h => h ▸ ⟨ctx.slice_top_mem hKB hSF, hS⟩⟩
    dsimp only [p]; rw [hEq, card_singleton]
  have hp1 : p 1 ≤ 1 := ctx.slice_one_le_one_of_k2 hKdS hc
  have hdeg2 : ∀ x ∈ S, ((sl.filter (·.card = 2)).filter (x ∈ ·)).card ≤ 2 := fun x hxS => by
    by_contra hgt
    obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq
      (by omega : 3 ≤ ((sl.filter (·.card = 2)).filter (x ∈ ·)).card)
    obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := card_eq_three.1 hTc
    have hX := mem_filter.1 (hTs (by simp : X ∈ ({X, Y, Z} : Finset (Finset ℕ))))
    have hY := mem_filter.1 (hTs (by simp : Y ∈ ({X, Y, Z} : Finset (Finset ℕ))))
    have hZ := mem_filter.1 (hTs (by simp : Z ∈ ({X, Y, Z} : Finset (Finset ℕ))))
    have hX2 := mem_filter.1 hX.1; have hY2 := mem_filter.1 hY.1; have hZ2 := mem_filter.1 hZ.1
    obtain ⟨y1, hy1⟩ := card_eq_one.1 (by rw [card_erase_of_mem hX.2, hX2.2] : (X.erase x).card = 1)
    obtain ⟨y2, hy2⟩ := card_eq_one.1 (by rw [card_erase_of_mem hY.2, hY2.2] : (Y.erase x).card = 1)
    obtain ⟨y3, hy3⟩ := card_eq_one.1 (by rw [card_erase_of_mem hZ.2, hZ2.2] : (Z.erase x).card = 1)
    have hXeq : X = {x, y1} := by rw [← insert_erase hX.2, hy1]
    have hYeq : Y = {x, y2} := by rw [← insert_erase hY.2, hy2]
    have hZeq : Z = {x, y3} := by rw [← insert_erase hZ.2, hy3]
    have hy1n : y1 ≠ x := (mem_erase.1 (hy1 ▸ mem_singleton_self y1)).1
    have hy2n : y2 ≠ x := (mem_erase.1 (hy2 ▸ mem_singleton_self y2)).1
    have hy3n : y3 ≠ x := (mem_erase.1 (hy3 ▸ mem_singleton_self y3)).1
    have h12 : y1 ≠ y2 := fun h => hXY (by rw [hXeq, hYeq, h])
    have h13 : y1 ≠ y3 := fun h => hXZ (by rw [hXeq, hZeq, h])
    have h23 : y2 ≠ y3 := fun h => hYZ (by rw [hYeq, hZeq, h])
    obtain ⟨u, v, _, hKeq⟩ := card_eq_two.1 hc
    have hxK : x ∉ K := disjoint_right.1 hKdS hxS
    have hy1K : y1 ∉ K := disjoint_right.1 hKdS (mem_powerset.1 (hslSub hX2.1) (hXeq ▸ by simp))
    have hy2K : y2 ∉ K := disjoint_right.1 hKdS (mem_powerset.1 (hslSub hY2.1) (hYeq ▸ by simp))
    have hy3K : y3 ∉ K := disjoint_right.1 hKdS (mem_powerset.1 (hslSub hZ2.1) (hZeq ▸ by simp))
    have h6eq : ({u, v, x, y1, y2, y3} : Finset ℕ) = K ∪ {x, y1, y2, y3} := by
      rw [hKeq]; ext t; simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro ((rfl | rfl) | (rfl | rfl | rfl | rfl)) <;> simp
    have h6c : ({u, v, x, y1, y2, y3} : Finset ℕ).card = 6 := by
      rw [h6eq, card_union_of_disjoint, hc,
        card_insert_of_notMem (by simp [hy1n.symm, hy2n.symm, hy3n.symm]),
        card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
      rw [disjoint_right]; intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have h1eq : ({u, v, x, y1} : Finset ℕ) = X ∪ K := by
      rw [hXeq, hKeq]; ext t; simp only [mem_union, mem_insert, mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
        fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp⟩
    have h2eq : ({u, v, x, y2} : Finset ℕ) = Y ∪ K := by
      rw [hYeq, hKeq]; ext t; simp only [mem_union, mem_insert, mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
        fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp⟩
    have h3eq : ({u, v, x, y3} : Finset ℕ) = Z ∪ K := by
      rw [hZeq, hKeq]; ext t; simp only [mem_union, mem_insert, mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
        fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp⟩
    exact ctx.no_three_quads_inter_three h6c
      (h1eq ▸ ((mem_slice_iff_union hKdS).1 hX2.1).2)
      (h2eq ▸ ((mem_slice_iff_union hKdS).1 hY2.1).2)
      (h3eq ▸ ((mem_slice_iff_union hKdS).1 hZ2.1).2)
  have h3p2 : 3 * p 2 ≤ p 3 + 10 := by
    have hb := level_bipartite_bound hslSub (k := 2) (l := 3) (u := 2) (v := 1) (by omega)
      (by omega)
      (fun L hL _ => by
        by_contra hgt
        obtain ⟨H, hHs, hHc⟩ := exists_subset_card_eq
          (by omega : 3 ≤ ((L.powersetCard 2).filter (· ∈ sl)).card)
        obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := card_eq_three.1 hHc
        have hX := mem_filter.1 (hHs (by simp : X ∈ ({X, Y, Z} : Finset (Finset ℕ))))
        have hY := mem_filter.1 (hHs (by simp : Y ∈ ({X, Y, Z} : Finset (Finset ℕ))))
        have hZ := mem_filter.1 (hHs (by simp : Z ∈ ({X, Y, Z} : Finset (Finset ℕ))))
        have hdL := hKdS.symm.mono_left (mem_powersetCard.1 hL).1
        have hdX := hdL.mono_left (mem_powersetCard.1 hX.1).1
        have hdY := hdL.mono_left (mem_powersetCard.1 hY.1).1
        have hdZ := hdL.mono_left (mem_powersetCard.1 hZ.1).1
        have hneU : ∀ {P Q}, Disjoint P K → Disjoint Q K → P ≠ Q → P ∪ K ≠ Q ∪ K :=
          fun dP dQ hPQ h => hPQ (by
            have := congrArg (· \ K) h
            simpa [union_sdiff_cancel_right dP, union_sdiff_cancel_right dQ] using this)
        exact ctx.no_three_quads_in_five (S := L ∪ K)
          (by rw [card_union_of_disjoint hdL, (mem_powersetCard.1 hL).2, hc])
          ((mem_slice_iff_union hKdS).1 hX.2).2 ((mem_slice_iff_union hKdS).1 hY.2).2
          ((mem_slice_iff_union hKdS).1 hZ.2).2
          (union_subset_union (mem_powersetCard.1 hX.1).1 subset_rfl)
          (union_subset_union (mem_powersetCard.1 hY.1).1 subset_rfl)
          (union_subset_union (mem_powersetCard.1 hZ.1).1 subset_rfl)
          (hneU hdX hdY hXY) (hneU hdX hdZ hXZ) (hneU hdY hdZ hYZ)
          (by rw [card_union_of_disjoint hdX, (mem_powersetCard.1 hX.1).2, hc])
          (by rw [card_union_of_disjoint hdY, (mem_powersetCard.1 hY.1).2, hc])
          (by rw [card_union_of_disjoint hdZ, (mem_powersetCard.1 hZ.1).2, hc]))
      (fun L hL hLn => by
        by_contra hgt
        obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1
          (by omega : 1 < ((L.powersetCard 2).filter (· ∈ sl)).card)
        have hX' := mem_filter.1 hX; have hY' := mem_filter.1 hY
        have hXL := mem_powersetCard.1 hX'.1; have hYL := mem_powersetCard.1 hY'.1
        have hlt : X.card < (X ∪ Y).card := card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨subset_union_left, fun h => hXY (eq_of_subset_of_card_le (h ▸ subset_union_right)
              (by omega)).symm⟩)
        have hEq : X ∪ Y = L := eq_of_subset_of_card_le (union_subset hXL.1 hYL.1)
          (by have := (mem_powersetCard.1 hL).2; omega)
        exact hLn (hEq ▸ hslUC X hX'.2 Y hY'.2))
    rw [hS] at hb; have hc53 : Nat.choose 5 3 = 10 := rfl
    have hp3le : p 3 ≤ 10 := (card_le_card fun X hX =>
      mem_powersetCard.2 ⟨mem_powerset.1 (hslSub (mem_filter.1 hX).1), (mem_filter.1 hX).2⟩).trans
      (by rw [card_powersetCard, hS]; decide)
    rw [show 5 - 2 = 3 by rfl, show 3 - 2 = 1 by rfl, Nat.choose_one_right, hc53] at hb
    dsimp only [p] at *; omega
  have hA1_in : (∃ X ∈ sl, e₀ ∉ X) → A₁ ∈ sl := fun ⟨X, hX, he0X⟩ => by
    simpa [union_eq_right.2 (hA1sub X (mem_powerset.1 (hslSub hX)) he0X)] using
      slice_closed_with ctx.closed hA₁ hA1S hX
  have hA2_in : (∃ X ∈ sl, d ∉ X) → A₂ ∈ sl := fun ⟨X, hX, hdX⟩ => by
    simpa [union_eq_right.2 (hA2sub X (mem_powerset.1 (hslSub hX)) hdX)] using
      slice_closed_with ctx.closed hA₂ hA2S hX
  have h12 : A₁ ≠ A₂ := fun heq => by
    have hnot : e₀ ∉ A₁ := fun he1 => by
      have h5 : S ⊆ A₁ := fun x hx => by
        by_cases hxe : x = e₀
        · exact hxe ▸ he1
        · exact hA1sub {x} (singleton_subset_iff.2 hx) (by simp [Ne.symm hxe])
            (mem_singleton_self x)
      have := card_le_card h5; omega
    exact hnot (heq ▸ he2)
  rw [hsumLev, hp0, hp5]; change (sl.filter (·.card = 1)).card ≤ 1 at hp1
  dsimp only [p] at *
  rcases (show 2 ≤ (sl.filter (·.card = 4)).card ∨ (sl.filter (·.card = 4)).card = 1 ∨
      (sl.filter (·.card = 4)).card = 0 by omega) with h4_2 | h4_1 | h4_0
  · omega
  · have hp2_2 : (sl.filter (·.card = 2)).card ≤ 2 := by
      have hnotboth : A₁ ∉ sl ∨ A₂ ∉ sl := by
        by_contra h; push Not at h
        have hsub : ({A₁, A₂} : Finset (Finset ℕ)) ⊆ sl.filter (·.card = 4) := fun X hX => by
          simp only [mem_insert, mem_singleton] at hX
          rcases hX with rfl | rfl
          · exact mem_filter.2 ⟨h.1, hc₁⟩
          · exact mem_filter.2 ⟨h.2, hc₂⟩
        have := (by rw [card_pair h12] : 2 ≤ ({A₁,
            A₂} : Finset (Finset ℕ)).card).trans (card_le_card hsub)
        omega
      rcases hnotboth with hn1 | hn2
      · have hEq : (sl.filter (·.card = 2)).filter (e₀ ∈ ·) = sl.filter (·.card = 2) :=
          filter_true_of_mem fun X hX => by
            by_contra hne0; exact hn1 (hA1_in ⟨X, (mem_filter.1 hX).1, hne0⟩)
        rw [← hEq]; exact hdeg2 e₀ (hA2S he2)
      · have hEq : (sl.filter (·.card = 2)).filter (d ∈ ·) = sl.filter (·.card = 2) :=
          filter_true_of_mem fun X hX => by
            by_contra hnd; exact hn2 (hA2_in ⟨X, (mem_filter.1 hX).1, hnd⟩)
        rw [← hEq]; exact hdeg2 d (hA1S hd1)
    omega
  · have hall_de : ∀ X ∈ sl, ({d, e₀} : Finset ℕ) ⊆ X := fun X hX t ht => by
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · by_contra hnd
        have h2m : A₂ ∈ sl.filter (·.card = 4) := mem_filter.2 ⟨hA2_in ⟨X, hX, hnd⟩, hc₂⟩
        have := card_pos.2 ⟨A₂, h2m⟩; omega
      · by_contra hne0
        have h1m : A₁ ∈ sl.filter (·.card = 4) := mem_filter.2 ⟨hA1_in ⟨X, hX, hne0⟩, hc₁⟩
        have := card_pos.2 ⟨A₁, h1m⟩; omega
    have hp1_0 : (sl.filter (·.card = 1)).card = 0 :=
      card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
      have h2 := (by rw [card_pair hde] : 2 ≤ ({d, e₀} : Finset ℕ).card).trans
        (card_le_card (hall_de X (mem_filter.1 hX).1))
      have := (mem_filter.1 hX).2; omega)
    have hp2_1 : (sl.filter (·.card = 2)).card ≤ 1 := (card_le_card (fun X hX => mem_singleton.2
      (eq_of_subset_of_card_le (hall_de X (mem_filter.1 hX).1)
        (by rw [card_pair hde, (mem_filter.1 hX).2])).symm :
      sl.filter (·.card = 2) ⊆ {{d, e₀}})).trans (by simp)
    omega

/-- **Bošnjak–Marković Lemma 3.4.** An 11-element counterexample contains no two distinct
4-element sets sharing 3 elements (equivalently, lying in a 5-element set). -/
theorem no_two_quads_in_five (ctx : BM11Ctx) {A₁ A₂ : Finset ℕ}
    (hA₁ : A₁ ∈ ctx.F) (hA₂ : A₂ ∈ ctx.F) (hc₁ : A₁.card = 4) (hc₂ : A₂.card = 4)
    (hinter : (A₁ ∩ A₂).card = 3) : False := by
  obtain ⟨a, b, c, hab, hac, hbc, hABeq⟩ := card_eq_three.1 hinter
  have hmem3 : ∀ x ∈ ({a, b, c} : Finset ℕ), x ∈ A₁ ∧ x ∈ A₂ := fun x hx =>
    mem_inter.1 (hABeq.symm ▸ hx)
  have ha1 := (hmem3 a (by simp)).1; have ha2 := (hmem3 a (by simp)).2
  have hb1 := (hmem3 b (by simp)).1; have hb2 := (hmem3 b (by simp)).2
  have hc1 := (hmem3 c (by simp)).1; have hc2 := (hmem3 c (by simp)).2
  have hsub3_1 : ({a, b, c} : Finset ℕ) ⊆ A₁ := fun x hx => (hmem3 x hx).1
  have hsub3_2 : ({a, b, c} : Finset ℕ) ⊆ A₂ := fun x hx => (hmem3 x hx).2
  have h3c : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  obtain ⟨d, hd⟩ := card_eq_one.1 (by rw [card_sdiff, inter_eq_left.2 hsub3_1, hc₁, h3c] : (A₁ \ {a,
      b, c}).card = 1)
  obtain ⟨e₀, he₀⟩ := card_eq_one.1 (by rw [card_sdiff, inter_eq_left.2 hsub3_2, hc₂,
      h3c] : (A₂ \ {a, b, c}).card = 1)
  have hdM : d ∈ A₁ \ {a, b, c} := hd ▸ mem_singleton_self d
  have heM : e₀ ∈ A₂ \ {a, b, c} := he₀ ▸ mem_singleton_self e₀
  have hd1 : d ∈ A₁ := (mem_sdiff.1 hdM).1; have he2 : e₀ ∈ A₂ := (mem_sdiff.1 heM).1
  have hdn : d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    have := (mem_sdiff.1 hdM).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
  have hen : e₀ ≠ a ∧ e₀ ≠ b ∧ e₀ ≠ c := by
    have := (mem_sdiff.1 heM).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
  have hA1eq : A₁ = {a, b, c, d} := by
    have hU := union_sdiff_of_subset hsub3_1
    rw [hd] at hU; ext x; rw [← hU]; simp only [mem_union, mem_insert, mem_singleton]
    exact ⟨fun h => by rcases h with (rfl | rfl | rfl) | rfl <;> simp,
      fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
  have hA2eq : A₂ = {a, b, c, e₀} := by
    have hU := union_sdiff_of_subset hsub3_2
    rw [he₀] at hU; ext x; rw [← hU]; simp only [mem_union, mem_insert, mem_singleton]
    exact ⟨fun h => by rcases h with (rfl | rfl | rfl) | rfl <;> simp,
      fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
  have hde : d ≠ e₀ := fun h => by
    have hd2 : d ∈ A₂ := h ▸ he2
    have h4 : A₁ ⊆ A₁ ∩ A₂ := fun x hx => mem_inter.2 ⟨hx, by
      rw [hA1eq] at hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
    have := card_le_card h4; omega
  let e : Fin 5 → ℕ := ![a, b, c, d, e₀]
  have he : Function.Injective e := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  set S : Finset ℕ := univ.image e
  have hS : S.card = 5 := by rw [card_image_of_injective _ he, card_univ, Fintype.card_fin]
  have hA1S : A₁ ⊆ S := by
    rw [hA1eq]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_image.2 ⟨0, mem_univ _, rfl⟩
    · exact mem_image.2 ⟨1, mem_univ _, rfl⟩
    · exact mem_image.2 ⟨2, mem_univ _, rfl⟩
    · exact mem_image.2 ⟨3, mem_univ _, rfl⟩
  have hA2S : A₂ ⊆ S := by
    rw [hA2eq]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_image.2 ⟨0, mem_univ _, rfl⟩
    · exact mem_image.2 ⟨1, mem_univ _, rfl⟩
    · exact mem_image.2 ⟨2, mem_univ _, rfl⟩
    · exact mem_image.2 ⟨4, mem_univ _, rfl⟩
  have hSF : S ∈ ctx.F := by
    have hU : A₁ ∪ A₂ = S := eq_of_subset_of_card_le (union_subset hA1S hA2S) (by
      have := card_union_add_card_inter A₁ A₂; omega)
    exact hU ▸ ctx.closed _ hA₁ _ hA₂
  have hSU : S ⊆ ground ctx.F := subset_ground hSF
  have hUScard : (ground ctx.F \ S).card = 6 := by
    rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card, hS]
  let wS : Fin 5 → ℕ := ![4, 4, 4, 4, 4]
  let w := mkWeight e wS 1
  have hwt : ∀ s : Finset (Fin 5), wt_l32 (encFin s) = ∑ i ∈ s, wS i :=
    Vaughan.sum_fin_eq_wt5 4 4 4 4 4
  have htotW : (∑ i : Fin 5, wS i) + (11 - 5) * 1 = 26 := by decide
  have hwt_pos : 0 < ∑ x ∈ ground ctx.F, w x := by
    rw [ctx.sum_mkWeight_ground he hSU wS 1, htotW]; omega
  have hcode1 : encFin (pullFin e A₁) = 15 := by
    have : A₁ = ({0, 1, 2, 3} : Finset (Fin 5)).image e := by rw [hA1eq]; ext x; simp [e]
    rw [this, encFin_pullFin_image he]; decide
  have hcode2 : encFin (pullFin e A₂) = 23 := by
    have : A₂ = ({0, 1, 2, 4} : Finset (Fin 5)).image e := by rw [hA2eq]; ext x; simp [e]
    rw [this, encFin_pullFin_image he]; decide
  have hcl15 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 15 ∈ ctx.sliceCodes e K := fun K =>
    hcode1 ▸ ctx.sliceCodes_closed_of_mem e K hA₁ hA1S
  have hcl23 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 23 ∈ ctx.sliceCodes e K := fun K =>
    hcode2 ▸ ctx.sliceCodes_closed_of_mem e K hA₂ hA2S
  have hshare : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ x ∈ ctx.sliceCodes e K, ((wt_l32 x : ℤ) - (13 - (K.card : ℤ))) := by
    intro K hK
    rw [ctx.sliceShare_eq_codes_sum he hSU wS 1 hK hwt, htotW]
    conv_rhs => rw [mul_sum]
    exact sum_congr rfl fun x _ => by push_cast; ring
  have hshareCard : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ X ∈ slice ctx.F S K, (4 * (X.card : ℤ) + (K.card : ℤ) - 13) := by
    intro K hK
    rw [ctx.sliceShare_eq_sum hSU w hK]
    conv_rhs => rw [mul_sum]
    have htot := ctx.sum_mkWeight_ground he hSU wS 1; rw [htotW] at htot
    refine sum_congr rfl fun X hX => ?_
    have hXS := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
    have hXsum : ∑ a ∈ X, (w a : ℤ) = 4 * (X.card : ℤ) := by
      have h4 : ∀ a ∈ X, (w a : ℤ) = 4 := fun a ha => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 (hXS ha)
        simp only [w, mkWeight_apply he wS 1 i, wS]; fin_cases i <;> rfl
      rw [sum_congr rfl h4, sum_const, nsmul_eq_mul]; ring
    have hKsum : ∑ a ∈ K, (w a : ℤ) = (K.card : ℤ) := by
      have h1 : ∀ a ∈ K, (w a : ℤ) = 1 := fun a ha => by
        have han : a ∉ univ.image e := (mem_sdiff.1 (hK ha)).2
        simp [w, mkWeight_outside wS 1 han]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    have hUsum : ∑ a ∈ ground ctx.F, (w a : ℤ) = 26 := by rw [← Nat.cast_sum, htot]; rfl
    rw [hXsum, hKsum, hUsum]; ring
  have hk0 : -4 ≤ ctx.sliceShare S w ∅ := by
    rw [hshareCard (empty_subset _)]
    set sl := slice ctx.F S ∅
    have hd0 : Disjoint (∅ : Finset ℕ) S := disjoint_empty_left S
    have hcore : ({∅, A₁, A₂, S} : Finset (Finset ℕ)) ⊆ sl := fun X hX => by
      simp only [mem_insert, mem_singleton] at hX; rw [mem_slice_iff_union hd0]
      rcases hX with rfl | rfl | rfl | rfl
      · exact ⟨empty_subset S, by simpa using ctx.empty_mem⟩
      · exact ⟨hA1S, by simpa using hA₁⟩
      · exact ⟨hA2S, by simpa using hA₂⟩
      · exact ⟨subset_rfl, by simpa using hSF⟩
    rw [← union_sdiff_of_subset hcore, sum_union disjoint_sdiff]
    have h12 : A₁ ≠ A₂ := fun h => by
      have : d ∈ A₂ := h ▸ hd1; rw [hA2eq] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with h' | h' | h' | h'
      · exact hdn.1 h'
      · exact hdn.2.1 h'
      · exact hdn.2.2 h'
      · exact hde h'
    have h0n1 : (∅ : Finset ℕ) ≠ A₁ := fun h => by rw [← h] at hc₁; simp at hc₁
    have h0n2 : (∅ : Finset ℕ) ≠ A₂ := fun h => by rw [← h] at hc₂; simp at hc₂
    have h0nS : (∅ : Finset ℕ) ≠ S := fun h => by rw [← h] at hS; simp at hS
    have h1nS : A₁ ≠ S := fun h => by rw [h, hS] at hc₁; omega
    have h2nS : A₂ ≠ S := fun h => by rw [h, hS] at hc₂; omega
    have hsumCore : ∑ X ∈ ({∅, A₁, A₂, S} : Finset (Finset ℕ)),
        (4 * (X.card : ℤ) + ((∅ : Finset ℕ).card : ℤ) - 13) = 0 := by
      rw [sum_insert (by simp [h0n1, h0n2, h0nS]), sum_insert (by simp [h12, h1nS]),
        sum_insert (by simp [h2nS]), sum_singleton]
      simp [hc₁, hc₂, hS]
    set B3 := (sl \ {∅, A₁, A₂, S}).filter (·.card = 3)
    have hB3le : B3.card ≤ 2 := by
      by_contra hgt
      obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (by omega : 3 ≤ B3.card)
      obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := card_eq_three.1 hTc
      have hX := mem_filter.1 (hTs (by simp : X ∈ ({X, Y, Z} : Finset (Finset ℕ))))
      have hY := mem_filter.1 (hTs (by simp : Y ∈ ({X, Y, Z} : Finset (Finset ℕ))))
      have hZ := mem_filter.1 (hTs (by simp : Z ∈ ({X, Y, Z} : Finset (Finset ℕ))))
      obtain ⟨hXS, hXF⟩ := (mem_slice_iff_union hd0).1 (mem_sdiff.1 hX.1).1
      obtain ⟨hYS, hYF⟩ := (mem_slice_iff_union hd0).1 (mem_sdiff.1 hY.1).1
      obtain ⟨hZS, hZF⟩ := (mem_slice_iff_union hd0).1 (mem_sdiff.1 hZ.1).1
      exact ctx.no_three_triples_in_five hS (by simpa using hXF) (by simpa using hYF)
        (by simpa using hZF) hXS hYS hZS hXY hXZ hYZ hX.2 hY.2 hZ.2
    have hrest : -2 ≤ ∑ X ∈ sl \ {∅, A₁, A₂, S},
        (4 * (X.card : ℤ) + ((∅ : Finset ℕ).card : ℤ) - 13) := by
      rw [← sum_filter_add_sum_filter_not _ (·.card = 3)]
      have hm1 : ∀ X ∈ B3, (4 * (X.card : ℤ) + ((∅ : Finset ℕ).card : ℤ) - 13) = -1 :=
        fun X hX => by
        rw [(mem_filter.1 hX).2]; simp
      have h1 : ∑ X ∈ B3, (4 * (X.card : ℤ) + ((∅ : Finset ℕ).card : ℤ) - 13) = -(B3.card : ℤ) := by
        rw [sum_congr rfl hm1, sum_const, nsmul_eq_mul]; ring
      have h2 : 0 ≤ ∑ X ∈ (sl \ {∅, A₁, A₂, S}).filter (fun X => ¬ X.card = 3),
          (4 * (X.card : ℤ) + ((∅ : Finset ℕ).card : ℤ) - 13) := sum_nonneg fun X hX => by
        obtain ⟨hXd, hXc3⟩ := mem_filter.1 hX; obtain ⟨hXsl, hXnC⟩ := mem_sdiff.1 hXd
        obtain ⟨_, hXF0⟩ := (mem_slice_iff_union hd0).1 hXsl
        have := ctx.three_le_card (by simpa using hXF0) (fun h => hXnC (h ▸ by simp))
        simp; omega
      linarith
    linarith
  have hA1sub : ∀ X ⊆ S, e₀ ∉ X → X ⊆ A₁ := fun X hXS he0X y hy => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hXS hy)
    fin_cases i <;> dsimp [e] at he0X ⊢
    · exact ha1
    · exact hb1
    · exact hc1
    · exact hd1
    · exact absurd hy he0X
  have hA2sub : ∀ X ⊆ S, d ∉ X → X ⊆ A₂ := fun X hXS hdX y hy => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hXS hy)
    fin_cases i <;> dsimp [e] at hdX ⊢
    · exact ha2
    · exact hb2
    · exact hc2
    · exact absurd hy hdX
    · exact he2
  have hk_ge : ∀ K ∈ ctx.F.image (· \ S),
      (K.card = 1 ∨ K.card = 2 ∨ K.card = 4 ∨ K.card = 5 → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 3 → K ∉ ctx.F → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 3 → K ∈ ctx.F → -8 ≤ ctx.sliceShare S w K) ∧
      (K.card = 6 → K ∉ ctx.F → 26 ≤ ctx.sliceShare S w K) ∧
      (K.card = 6 → K ∈ ctx.F → 38 ≤ ctx.sliceShare S w K) := by
    intro K hKB
    have hKsub : K ⊆ ground ctx.F \ S := ctx.base_subset_sdiff hKB
    have hKdS : Disjoint K S := disjoint_sdiff.symm.mono_left hKsub
    have hKdisj : ∀ i : Fin 5, e i ∉ K := fun i hi =>
      (mem_sdiff.1 (hKsub hi)).2 (mem_image.2 ⟨i, mem_univ i, rfl⟩)
    have hBlt := ctx.sliceCodes_lt e K; have hBne := ctx.sliceCodes_nonempty e hKB
    have hBuc := ctx.sliceCodes_unionClosed e K; have h15K := hcl15 K; have h23K := hcl23 K
    have hp1_k3 : K.card = 3 →
        (({1, 2, 4, 8, 16} : Finset ℕ).filter (· ∈ ctx.sliceCodes e K)).card ≤ 2 := fun hc => by
      have hset : ({1, 2, 4, 8, 16} : Finset ℕ) = univ.image (fun i : Fin 5 => 2 ^ i.val) := by
        decide
      rw [hset, ctx.card_pow2_filter_sliceCodes he hKdS]
      by_contra hgt
      obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq
        (by omega : 3 ≤ (univ.filter (fun i : Fin 5 => insert (e i) K ∈ ctx.F)).card)
      obtain ⟨i1, i2, i3, h12, h13, h23, rfl⟩ := card_eq_three.1 hTc
      obtain ⟨u, v, w0, _, _, _, hKeq⟩ := card_eq_three.1 hc
      have h1F : insert (e i1) K ∈ ctx.F :=
        (mem_filter.1 (hTs (by simp : i1 ∈ ({i1, i2, i3} : Finset (Fin 5))))).2
      have h2F : insert (e i2) K ∈ ctx.F :=
        (mem_filter.1 (hTs (by simp : i2 ∈ ({i1, i2, i3} : Finset (Fin 5))))).2
      have h3F : insert (e i3) K ∈ ctx.F :=
        (mem_filter.1 (hTs (by simp : i3 ∈ ({i1, i2, i3} : Finset (Fin 5))))).2
      have h6eq : ({u, v, w0, e i1, e i2, e i3} : Finset ℕ) = K ∪ {e i1, e i2, e i3} := by
        rw [hKeq]; ext x; simp only [mem_union, mem_insert, mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
          fun h => by rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp⟩
      have h6c : ({u, v, w0, e i1, e i2, e i3} : Finset ℕ).card = 6 := by
        rw [h6eq, card_union_of_disjoint, hc,
          card_insert_of_notMem (by simp [he.ne h12, he.ne h13]), card_pair (he.ne h23)]
        rw [disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact hKdisj _
      have heq4 : ∀ i : Fin 5, ({u, v, w0, e i} : Finset ℕ) = insert (e i) K := fun i => by
        rw [hKeq]; ext x; simp only [mem_insert, mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
          fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
      exact ctx.no_three_quads_inter_three h6c (heq4 i1 ▸ h1F) (heq4 i2 ▸ h2F) (heq4 i3 ▸ h3F)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (hc | hc | hc | hc)
      · rw [hshareCard hKsub]; linarith [ctx.uniform5_k1_nonneg hS hSF hKB hKdS hc]
      · rw [hshareCard hKsub]
        linarith [ctx.lemma34_k2_nonneg hS hSF hA₁ hA₂ hA1S hA2S hc₁ hc₂ hde hd1 he2 hA1sub hA2sub
            hKB hKdS hc]
      · rw [hshare hKsub, hc, show (13 : ℤ) - ((4 : ℕ) : ℤ) = 9 by norm_num]
        linarith [l34_k4 hBlt hBne hBuc h15K h23K]
      · rw [hshare hKsub, hc, show (13 : ℤ) - ((5 : ℕ) : ℤ) = 8 by norm_num]
        linarith [l34_k5 hBlt hBne hBuc h15K h23K]
    · intro hc hnF; rw [hshare hKsub, hc, show (13 : ℤ) - ((3 : ℕ) : ℤ) = 10 by norm_num]
      linarith [l34_k3_no0 hBlt hBne hBuc h15K h23K
        (fun h0 => hnF ((ctx.zero_mem_sliceCodes_iff e hKdS).1 h0)) (hp1_k3 hc)]
    · intro hc hF; rw [hshare hKsub, hc, show (13 : ℤ) - ((3 : ℕ) : ℤ) = 10 by norm_num]
      linarith [l34_k3_in0 hBlt hBne hBuc h15K h23K ((ctx.zero_mem_sliceCodes_iff e hKdS).2 hF)
          (hp1_k3 hc)]
    · intro hc hnF; rw [hshare hKsub, hc, show (13 : ℤ) - ((6 : ℕ) : ℤ) = 7 by norm_num]
      linarith [l34_k6_no0 hBlt hBne hBuc h15K h23K (fun h0 => hnF
          ((ctx.zero_mem_sliceCodes_iff e hKdS).1 h0))]
    · intro hc hF; rw [hshare hKsub, hc, show (13 : ℤ) - ((6 : ℕ) : ℤ) = 7 by norm_num]
      linarith [l34_k6_in0 hBlt hBne hBuc h15K h23K ((ctx.zero_mem_sliceCodes_iff e hKdS).2 hF)]
  set U := ground ctx.F
  set G := ctx.F.filter (fun K => K ⊆ U \ S ∧ K.card = 3)
  have hGle4 : G.card ≤ 4 := ctx.card_triples_sub_le_four (by omega)
  have hGsub : ∀ K ∈ G, K ∈ ctx.F.image (· \ S) ∧ K ≠ ∅ ∧ K ≠ U \ S := fun K hK => by
    obtain ⟨hKF, hKsub, hKc⟩ := mem_filter.1 hK
    exact ⟨mem_image.2 ⟨K, hKF, sdiff_eq_left.2 (disjoint_sdiff.symm.mono_left hKsub)⟩,
      fun h => by rw [h] at hKc; simp at hKc, fun h => by rw [h, hUScard] at hKc; omega⟩
  have hnonbad : ∀ K ∈ ctx.F.image (· \ S), K ≠ ∅ → K ≠ U \ S → K ∉ G →
      0 ≤ ctx.sliceShare S w K := by
    intro K hKB hne0 hneT hnG
    have hKsub : K ⊆ U \ S := ctx.base_subset_sdiff hKB
    have hKpos : 0 < K.card := card_pos.2 (nonempty_iff_ne_empty.2 hne0)
    have hKlt : K.card < 6 := by
      have hle : K.card ≤ 6 := (card_le_card hKsub).trans hUScard.le
      by_contra hge; exact hneT (eq_of_subset_of_card_le hKsub (by omega))
    have hc := hk_ge K hKB
    rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 ∨ K.card = 5 by omega) with
      h | h | h | h | h
    · exact hc.1 (Or.inl h)
    · exact hc.1 (Or.inr (Or.inl h))
    · exact hc.2.1 h (fun hF => hnG (mem_filter.2 ⟨hF, hKsub, h⟩))
    · exact hc.1 (Or.inr (Or.inr (Or.inl h)))
    · exact hc.1 (Or.inr (Or.inr (Or.inr h)))
  have hBad : ∀ K ∈ G, -8 ≤ ctx.sliceShare S w K := fun K hK =>
    (hk_ge K (hGsub K hK).1).2.2.1 (mem_filter.1 hK).2.2 (mem_filter.1 hK).1
  by_cases hG2 : G.card ≤ 2
  · have hTop26 : 26 ≤ ctx.sliceShare S w (U \ S) := by
      have hc := hk_ge (U \ S) (ctx.top_mem_bases S)
      by_cases hF : U \ S ∈ ctx.F
      · linarith [hc.2.2.2.2 hUScard hF]
      · exact hc.2.2.2.1 hUScard hF
    have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w G hGsub hk0 hTop26 hBad hnonbad
    exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by omega)
  · obtain ⟨hTopF, -⟩ := ctx.exists_five_and_top_of_three_triples_in_six hUScard G
      (fun K hK => ⟨(mem_filter.1 hK).1, (mem_filter.1 hK).2.1, (mem_filter.1 hK).2.2⟩) (by omega)
    have hTop38 : 38 ≤ ctx.sliceShare S w (U \ S) :=
      (hk_ge (U \ S) (ctx.top_mem_bases S)).2.2.2.2 hUScard hTopF
    have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w G hGsub hk0 hTop38 hBad hnonbad
    exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by omega)

/-- Corollary of Lemma 3.4: any two distinct 4-sets in `ctx.F` share at most 2 elements. -/
theorem card_inter_quads_le_two (ctx : BM11Ctx) {A B : Finset ℕ}
    (hA : A ∈ ctx.F) (hB : B ∈ ctx.F) (hAB : A ≠ B) (hcA : A.card = 4) (hcB : B.card = 4) :
    (A ∩ B).card ≤ 2 := by
  have hle : (A ∩ B).card ≤ 4 := (card_le_card inter_subset_left).trans hcA.le
  by_contra hgt
  rcases (show (A ∩ B).card = 3 ∨ (A ∩ B).card = 4 by omega) with h3 | h4
  · exact ctx.no_two_quads_in_five hA hB hcA hcB h3
  · have hEq : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hAB (eq_of_subset_of_card_le (hEq ▸ inter_subset_right) (by omega))

/-! ### 6. Lemma 3.5: no two intersecting 3-sets -/

/-- Helper for Lemma 3.5 `k = 1`. -/
private theorem lemma35_k1_nonneg (ctx : BM11Ctx) {a b c d e₀ : ℕ} {S A₁ A₂ K : Finset ℕ}
    (hS : S.card = 5) (hSeq : S = {a, b, c, d, e₀})
    (hA1eq : A₁ = {a, b, c}) (hA2eq : A₂ = {a, d, e₀})
    (hSF : S ∈ ctx.F) (hA₁ : A₁ ∈ ctx.F) (hA₂ : A₂ ∈ ctx.F)
    (hA1S : A₁ ⊆ S) (hA2S : A₂ ⊆ S) (hc₁ : A₁.card = 3) (hc₂ : A₂.card = 3)
    (hbc : b ≠ c) (hde : d ≠ e₀) (h12 : A₁ ≠ A₂)
    (hdisj_bc_de : ∀ x ∈ ({b, c} : Finset ℕ), ∀ y ∈ ({d, e₀} : Finset ℕ), x ≠ y)
    (hKB : K ∈ ctx.F.image (· \ S)) (hKdS : Disjoint K S) (hc : K.card = 1) :
    0 ≤ ∑ X ∈ slice ctx.F S K,
      ((4 * (X.card : ℤ) + if a ∈ X then 4 else 0) + (K.card : ℤ) - 15) := by
  set sl := slice ctx.F S K
  set f : Finset ℕ → ℤ := fun X => (4 * (X.card : ℤ) + if a ∈ X then 4 else 0) + (K.card : ℤ) - 15
  have ha1 : a ∈ A₁ := hA1eq ▸ by simp
  have ha2 : a ∈ A₂ := hA2eq ▸ by simp
  have haS : a ∈ S := hA1S ha1
  have hSmem : S ∈ sl := ctx.slice_top_mem hKB hSF
  have hSf : f S = 10 := by simp [f, hS, hc, haS]
  have hXge2 : ∀ X ∈ sl, 2 ≤ X.card := fun X hX => by
    obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX
    have hKne : X ∪ K ≠ ∅ := fun h => by
      have : K = ∅ := subset_empty.1 (h ▸ subset_union_right); rw [this] at hc; simp at hc
    have h3 := ctx.three_le_card hXKF hKne
    rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hc] at h3; omega
  set Neg := sl.filter (fun X => f X < 0)
  set Pos := sl.filter (fun X => 0 ≤ f X)
  have hsplit : ∑ X ∈ sl, f X = ∑ X ∈ Pos, f X + ∑ X ∈ Neg, f X := by
    have hNegEq : Neg = sl.filter (fun X => ¬ 0 ≤ f X) := by ext X; simp [Neg]
    rw [hNegEq, sum_filter_add_sum_filter_not]
  set N3 := sl.filter (fun X => X.card = 3 ∧ a ∉ X)
  set N2a := sl.filter (fun X => X.card = 2 ∧ a ∈ X)
  set N2n := sl.filter (fun X => X.card = 2 ∧ a ∉ X)
  have hN3le1 : N3.card ≤ 1 := by
    by_contra hgt
    obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1 (by omega : 1 < N3.card)
    have hX' := mem_filter.1 hX; have hY' := mem_filter.1 hY
    obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX'.1
    obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 hY'.1
    have hXsub : X ⊆ S.erase a := fun x hx => mem_erase.2 ⟨fun h => hX'.2.2 (h ▸ hx), hXS hx⟩
    have hYsub : Y ⊆ S.erase a := fun x hx => mem_erase.2 ⟨fun h => hY'.2.2 (h ▸ hx), hYS hx⟩
    have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
    have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
      have := congrArg (· \ K) h
      simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
    have hXYi : 2 ≤ (X ∩ Y).card := by
      have := card_union_add_card_inter X Y
      have hle4 : (X ∪ Y).card ≤ 4 := (card_le_card (union_subset hXsub hYsub)).trans
        (by rw [card_erase_of_mem haS, hS])
      omega
    have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card := by
      have hEq : (X ∪ K) ∩ (Y ∪ K) = (X ∩ Y) ∪ K := by ext t; simp; tauto
      rw [hEq, card_union_of_disjoint (hdX.mono_left inter_subset_left), hc]; omega
    exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
      (by rw [card_union_of_disjoint hdX, hX'.2.1, hc])
      (by rw [card_union_of_disjoint hdY, hY'.2.1, hc])) (by omega)
  have hB2disj := ctx.slice_two_pairwiseDisjoint_of_k1 hKdS hc
  have hB2le2 : (sl.filter (·.card = 2)).card ≤ 2 := by
    have hsum2 : ∑ X ∈ sl.filter (·.card = 2), X.card ≤ S.card :=
      sum_card_le_of_pairwiseDisjoint hB2disj fun X hX =>
        mem_powerset.1 (slice_subset_powerset ctx.F S K (mem_filter.1 hX).1)
    have hl : ∑ X ∈ sl.filter (·.card = 2), X.card = 2 * (sl.filter (·.card = 2)).card := by
      rw [sum_congr rfl fun X hX => (mem_filter.1 hX).2, sum_const, smul_eq_mul, mul_comm]
    omega
  have hN2sum : N2a.card + N2n.card = (sl.filter (·.card = 2)).card := by
    have h1 : N2a = (sl.filter (·.card = 2)).filter (a ∈ ·) := by ext X; simp [N2a, and_assoc]
    have h2 : N2n = (sl.filter (·.card = 2)).filter (fun X => ¬ a ∈ X) := by
      ext X; simp [N2n, and_assoc]
    rw [h1, h2]; exact card_filter_add_not _ _
  have hNegSum : ∑ X ∈ Neg, f X = -2 * (N3.card : ℤ) - 2 * (N2a.card : ℤ) - 6 * (N2n.card : ℤ) := by
    have hNegU : Neg = N3 ∪ (N2a ∪ N2n) := by
      ext X; simp only [Neg, N3, N2a, N2n, mem_filter, mem_union]
      constructor
      · rintro ⟨hX, hf⟩; have h2 := hXge2 X hX; simp only [f, hc] at hf
        by_cases haX : a ∈ X
        · simp only [haX, ↓reduceIte] at hf; right; left; exact ⟨hX, by omega, haX⟩
        · simp only [haX, ↓reduceIte] at hf
          by_cases h3 : X.card = 3
          · left; exact ⟨hX, h3, haX⟩
          · right; right; exact ⟨hX, by omega, haX⟩
      · rintro (⟨hX, h3, haX⟩ | ⟨hX, h2, haX⟩ | ⟨hX, h2, haX⟩)
        · exact ⟨hX, by simp [f, hc, h3, haX]⟩
        · exact ⟨hX, by simp [f, hc, h2, haX]⟩
        · exact ⟨hX, by simp [f, hc, h2, haX]⟩
    have hd1 : Disjoint N3 (N2a ∪ N2n) := disjoint_left.2 fun X h1 h2 => by
      simp only [N3, N2a, N2n, mem_filter, mem_union] at h1 h2; omega
    have hd2 : Disjoint N2a N2n := disjoint_left.2 fun X h1 h2 =>
      (mem_filter.1 h2).2.2 (mem_filter.1 h1).2.2
    rw [hNegU, sum_union hd1, sum_union hd2]
    have s3 : ∑ X ∈ N3, f X = -2 * (N3.card : ℤ) := by
      have hf3 : ∀ X ∈ N3, f X = -2 := fun X hX => by
        have := (mem_filter.1 hX).2; simp [f, hc, this.1, this.2]
      rw [sum_congr rfl hf3, sum_const, nsmul_eq_mul]; ring
    have s2a : ∑ X ∈ N2a, f X = -2 * (N2a.card : ℤ) := by
      have hf2a : ∀ X ∈ N2a, f X = -2 := fun X hX => by
        have := (mem_filter.1 hX).2; simp [f, hc, this.1, this.2]
      rw [sum_congr rfl hf2a, sum_const, nsmul_eq_mul]; ring
    have s2n : ∑ X ∈ N2n, f X = -6 * (N2n.card : ℤ) := by
      have hf2n : ∀ X ∈ N2n, f X = -6 := fun X hX => by
        have := (mem_filter.1 hX).2; simp [f, hc, this.1, this.2]
      rw [sum_congr rfl hf2n, sum_const, nsmul_eq_mul]; ring
    linarith
  have hPos_ge : ∀ T ⊆ Pos, ∑ X ∈ T, f X ≤ ∑ X ∈ Pos, f X := fun T hT => by
    rw [← union_sdiff_of_subset hT, sum_union disjoint_sdiff]
    have hnn : 0 ≤ ∑ X ∈ Pos \ T, f X := sum_nonneg fun X hX => (mem_filter.1 (mem_sdiff.1 hX).1).2
    linarith
  by_cases hN2n2 : N2n.card ≤ 1
  · have hPos10 : 10 ≤ ∑ X ∈ Pos, f X := by
      have hle := hPos_ge {S} (singleton_subset_iff.2 (mem_filter.2 ⟨hSmem, by omega⟩))
      rw [sum_singleton] at hle; linarith
    linarith
  · have hN2nEq : N2n.card = 2 := by omega
    obtain ⟨X, Y, hXY, hEq2⟩ := card_eq_two.1 hN2nEq
    have hX := mem_filter.1 (hEq2.symm ▸ (by simp : X ∈ ({X, Y} : Finset (Finset ℕ))))
    have hY := mem_filter.1 (hEq2.symm ▸ (by simp : Y ∈ ({X, Y} : Finset (Finset ℕ))))
    have hdXY : Disjoint X Y := hB2disj (mem_filter.2 ⟨hX.1, hX.2.1⟩) (mem_filter.2 ⟨hY.1,
        hY.2.1⟩) hXY
    have hXYU : X ∪ Y = S.erase a := eq_of_subset_of_card_le
      (union_subset (fun x hx => mem_erase.2 ⟨fun h => hX.2.2 (h ▸ hx),
          mem_powerset.1 (slice_subset_powerset ctx.F S K hX.1) hx⟩)
        (fun x hx => mem_erase.2 ⟨fun h => hY.2.2 (h ▸ hx),
          mem_powerset.1 (slice_subset_powerset ctx.F S K hY.1) hx⟩))
      (by rw [card_union_of_disjoint hdXY, hX.2.1, hY.2.1, card_erase_of_mem haS, hS])
    have hSaF : f (S.erase a) = 2 := by simp [f, hc, card_erase_of_mem haS, hS]
    have hSaMem : S.erase a ∈ Pos := mem_filter.2
      ⟨hXYU ▸ slice_unionClosed ctx.closed S K X hX.1 Y hY.1, by omega⟩
    have hS_ne_Sa : S ≠ S.erase a := fun h => (mem_erase.1 (h ▸ haS)).1 rfl
    have hSa_eq : S.erase a = {b, c, d, e₀} := by
      have h4 : ({b, c, d, e₀} : Finset ℕ).card = 4 := by
        rw [card_insert_of_notMem (by simp [hbc, hdisj_bc_de b (by simp) d (by simp),
              hdisj_bc_de b (by simp) e₀ (by simp)]),
          card_insert_of_notMem (by simp [hdisj_bc_de c (by simp) d (by simp),
              hdisj_bc_de c (by simp) e₀ (by simp)]), card_pair hde]
      have hsub : S.erase a ⊆ {b, c, d, e₀} := fun t ht => by
        obtain ⟨hta, htS⟩ := mem_erase.1 ht
        rw [hSeq] at htS; simp only [mem_insert, mem_singleton] at htS
        rcases htS with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hta
        · simp
        · simp
        · simp
        · simp
      exact eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem haS, hS, h4])
    by_cases hXbc : X = {b, c} ∨ X = {d, e₀}
    · have hA1m : A₁ ∈ Pos := mem_filter.2 ⟨by
        have hbcSub : ({b, c} : Finset ℕ) ⊆ A₁ := fun t ht => by
          rw [hA1eq]; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> simp
        rcases hXbc with rfl | rfl
        · exact (union_eq_right.2 hbcSub) ▸ slice_closed_with ctx.closed hA₁ hA1S hX.1
        · have hYbc : Y = {b, c} := by
            have h1 : Y = ({b, c, d, e₀} : Finset ℕ) \ {d, e₀} := by
              rw [← hSa_eq, ← hXYU, union_sdiff_cancel_left hdXY]
            rw [h1]; ext t; simp only [mem_sdiff, mem_insert, mem_singleton]
            constructor
            · rintro ⟨(ht | ht | ht | ht), hnt⟩ <;> rw [ht] at hnt ⊢
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd (Or.inl rfl) hnt
              · exact absurd (Or.inr rfl) hnt
            · rintro (ht | ht) <;> rw [ht]
              · exact ⟨by simp, by simp [hdisj_bc_de b (by simp) d (by simp),
                    hdisj_bc_de b (by simp) e₀ (by simp)]⟩
              · exact ⟨by simp, by simp [hdisj_bc_de c (by simp) d (by simp),
                    hdisj_bc_de c (by simp) e₀ (by simp)]⟩
          exact (union_eq_right.2 hbcSub) ▸ slice_closed_with ctx.closed hA₁ hA1S (hYbc ▸ hY.1),
        by simp [f, hc, hc₁, ha1]⟩
      have hA2m : A₂ ∈ Pos := mem_filter.2 ⟨by
        have hdeSub : ({d, e₀} : Finset ℕ) ⊆ A₂ := fun t ht => by
          rw [hA2eq]; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> simp
        rcases hXbc with rfl | rfl
        · have hYde : Y = {d, e₀} := by
            have h1 : Y = ({b, c, d, e₀} : Finset ℕ) \ {b, c} := by
              rw [← hSa_eq, ← hXYU, union_sdiff_cancel_left hdXY]
            rw [h1]; ext t; simp only [mem_sdiff, mem_insert, mem_singleton]
            constructor
            · rintro ⟨(ht | ht | ht | ht), hnt⟩ <;> rw [ht] at hnt ⊢
              · exact absurd (Or.inl rfl) hnt
              · exact absurd (Or.inr rfl) hnt
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (ht | ht) <;> rw [ht]
              · exact ⟨by simp, by simp [(hdisj_bc_de b (by simp) d (by simp)).symm,
                    (hdisj_bc_de c (by simp) d (by simp)).symm]⟩
              · exact ⟨by simp, by simp [(hdisj_bc_de b (by simp) e₀ (by simp)).symm,
                    (hdisj_bc_de c (by simp) e₀ (by simp)).symm]⟩
          exact (union_eq_right.2 hdeSub) ▸ slice_closed_with ctx.closed hA₂ hA2S (hYde ▸ hY.1)
        · exact (union_eq_right.2 hdeSub) ▸ slice_closed_with ctx.closed hA₂ hA2S hX.1,
        by simp [f, hc, hc₂, ha2]⟩
      have hS_ne_1 : S ≠ A₁ := fun h => by rw [h, hc₁] at hS; omega
      have hS_ne_2 : S ≠ A₂ := fun h => by rw [h, hc₂] at hS; omega
      have hSa_ne_1 : S.erase a ≠ A₁ := fun h => (mem_erase.1 (h.symm ▸ ha1)).1 rfl
      have hSa_ne_2 : S.erase a ≠ A₂ := fun h => (mem_erase.1 (h.symm ▸ ha2)).1 rfl
      have hPos16 : 16 ≤ ∑ Z ∈ Pos, f Z := by
        have hle := hPos_ge {S, S.erase a, A₁, A₂} (fun Z hZ => by
          simp only [mem_insert, mem_singleton] at hZ
          rcases hZ with rfl | rfl | rfl | rfl
          · exact mem_filter.2 ⟨hSmem, by omega⟩
          · exact hSaMem
          · exact hA1m
          · exact hA2m)
        rw [sum_insert (by simp [hS_ne_Sa, hS_ne_1, hS_ne_2]),
          sum_insert (by simp [hSa_ne_1, hSa_ne_2]), sum_pair h12] at hle
        have hf1 : f A₁ = 2 := by simp [f, hc, hc₁, ha1]
        have hf2 : f A₂ = 2 := by simp [f, hc, hc₂, ha2]
        linarith
      linarith
    · have hXsub : X ⊆ ({b, c, d, e₀} : Finset ℕ) :=
        hSa_eq ▸ fun x hx => mem_erase.2 ⟨fun h => hX.2.2 (h ▸ hx),
          mem_powerset.1 (slice_subset_powerset ctx.F S K hX.1) hx⟩
      have hnotbc : ¬ X ⊆ {b, c} := fun h =>
        hXbc (Or.inl (eq_of_subset_of_card_le h (by rw [card_pair hbc, hX.2.1])))
      have hnotde : ¬ X ⊆ {d, e₀} := fun h =>
        hXbc (Or.inr (eq_of_subset_of_card_le h (by rw [card_pair hde, hX.2.1])))
      have hi1 : (X ∩ A₁).card = 1 := by
        have hle1 : (X ∩ A₁).card ≤ 1 := by
          by_contra hgt
          have hEq : X ∩ A₁ = X := eq_of_subset_of_card_le inter_subset_left (by omega)
          have hsub : X ⊆ A₁ := hEq ▸ inter_subset_right
          exact hnotbc fun x hx => by
            have := hsub hx; rw [hA1eq] at this; simp only [mem_insert, mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · exact absurd hx hX.2.2
            · exact Or.inl rfl
            · exact Or.inr rfl
        have hpos : 0 < (X ∩ A₁).card := by
          by_contra h0
          have h0e : X ∩ A₁ = ∅ := card_eq_zero.1 (by omega)
          exact hnotde fun x hx => by
            have hx4 := hXsub hx; simp only [mem_insert, mem_singleton] at hx4 ⊢
            rcases hx4 with hx' | hx' | hx' | hx' <;> rw [hx'] at hx ⊢
            · have hm : b ∈ X ∩ A₁ := mem_inter.2 ⟨hx, by rw [hA1eq]; simp⟩
              rw [h0e] at hm; exact absurd hm (notMem_empty b)
            · have hm : c ∈ X ∩ A₁ := mem_inter.2 ⟨hx, by rw [hA1eq]; simp⟩
              rw [h0e] at hm; exact absurd hm (notMem_empty c)
            · exact Or.inl rfl
            · exact Or.inr rfl
        omega
      have hXA1c : (X ∪ A₁).card = 4 := by have := card_union_add_card_inter X A₁; omega
      have hXA1f : f (X ∪ A₁) = 6 := by simp [f, hc, hXA1c, mem_union_right X ha1]
      have hXA1m : X ∪ A₁ ∈ Pos := mem_filter.2 ⟨slice_closed_with ctx.closed hA₁ hA1S hX.1,
          by omega⟩
      have hSne : S ≠ X ∪ A₁ := fun h => by rw [h, hXA1c] at hS; omega
      have hPos16 : 16 ≤ ∑ Z ∈ Pos, f Z := by
        have hle := hPos_ge {S, X ∪ A₁} (fun Z hZ => by
          simp only [mem_insert, mem_singleton] at hZ
          rcases hZ with rfl | rfl; exact mem_filter.2 ⟨hSmem, by omega⟩; exact hXA1m)
        rw [sum_pair hSne] at hle; linarith
      linarith

/-- Helper for Lemma 3.5 `k = 2`. -/
private theorem lemma35_k2_nonneg (ctx : BM11Ctx) {a b c d e₀ : ℕ} {S A₁ A₂ K : Finset ℕ}
    (hS : S.card = 5) (hSeq : S = {a, b, c, d, e₀})
    (hA1eq : A₁ = {a, b, c}) (hA2eq : A₂ = {a, d, e₀})
    (hSF : S ∈ ctx.F) (hA₁ : A₁ ∈ ctx.F) (hA₂ : A₂ ∈ ctx.F)
    (hA1S : A₁ ⊆ S) (hA2S : A₂ ⊆ S) (hc₁ : A₁.card = 3) (hc₂ : A₂.card = 3)
    (h12 : A₁ ≠ A₂) (hba : b ≠ a) (hca : c ≠ a) (hda : d ≠ a) (hea : e₀ ≠ a)
    (hdisj_bc_de : ∀ x ∈ ({b, c} : Finset ℕ), ∀ y ∈ ({d, e₀} : Finset ℕ), x ≠ y)
    (hKB : K ∈ ctx.F.image (· \ S)) (hKdS : Disjoint K S) (hc : K.card = 2) :
    0 ≤ ∑ X ∈ slice ctx.F S K,
      ((4 * (X.card : ℤ) + if a ∈ X then 4 else 0) + (K.card : ℤ) - 15) := by
  set sl := slice ctx.F S K
  set f : Finset ℕ → ℤ := fun X => (4 * (X.card : ℤ) + if a ∈ X then 4 else 0) + (K.card : ℤ) - 15
  have ha1 : a ∈ A₁ := hA1eq ▸ by simp
  have ha2 : a ∈ A₂ := hA2eq ▸ by simp
  have haS : a ∈ S := hA1S ha1
  have hSmem : S ∈ sl := ctx.slice_top_mem hKB hSF
  have hSf : f S = 11 := by simp [f, hS, hc, haS]
  have h0nsl : ∅ ∉ sl := fun h => ctx.no_card_two (by simpa using
      ((mem_slice_iff_union hKdS).1 h).2) hc
  set Neg := sl.filter (fun X => f X < 0)
  set Pos := sl.filter (fun X => 0 ≤ f X)
  have hsplit : ∑ X ∈ sl, f X = ∑ X ∈ Pos, f X + ∑ X ∈ Neg, f X := by
    have hNegEq : Neg = sl.filter (fun X => ¬ 0 ≤ f X) := by ext X; simp [Neg]
    rw [hNegEq, sum_filter_add_sum_filter_not]
  set N3 := sl.filter (fun X => X.card = 3 ∧ a ∉ X)
  set N2a := sl.filter (fun X => X.card = 2 ∧ a ∈ X)
  set N2n := sl.filter (fun X => X.card = 2 ∧ a ∉ X)
  set N1 := sl.filter (·.card = 1)
  have hN3le4 : N3.card ≤ 4 := (card_le_card (t := (S.erase a).powersetCard 3) fun X hX => by
    obtain ⟨hXsl, h3, haX⟩ := mem_filter.1 hX
    exact mem_powersetCard.2 ⟨fun x hx => mem_erase.2 ⟨fun h => haX (h ▸ hx),
      mem_powerset.1 (slice_subset_powerset ctx.F S K hXsl) hx⟩, h3⟩).trans
    (by rw [card_powersetCard, card_erase_of_mem haS, hS]; decide)
  have hN1le1 : N1.card ≤ 1 := ctx.slice_one_le_one_of_k2 hKdS hc
  have hB2disj : ((sl.filter (·.card = 2)) : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro X hX Y hY hXY
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne; obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
    have hX' := mem_filter.1 hX; have hY' := mem_filter.1 hY
    obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX'.1
    obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 hY'.1
    have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
    have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
      have := congrArg (· \ K) h
      simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
    have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card := by
      have hEq : (X ∪ K) ∩ (Y ∪ K) = (X ∩ Y) ∪ K := by ext t; simp; tauto
      rw [hEq, card_union_of_disjoint (hdX.mono_left inter_subset_left), hc]
      dsimp only [id] at hu
      have := card_pos.2 ⟨u, hu⟩; omega
    exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
      (by rw [card_union_of_disjoint hdX, hX'.2, hc])
      (by rw [card_union_of_disjoint hdY, hY'.2, hc])) (by omega)
  have hB2le2 : (sl.filter (·.card = 2)).card ≤ 2 := by
    have hsum2 : ∑ X ∈ sl.filter (·.card = 2), X.card ≤ S.card :=
      sum_card_le_of_pairwiseDisjoint hB2disj fun X hX =>
        mem_powerset.1 (slice_subset_powerset ctx.F S K (mem_filter.1 hX).1)
    have hl : ∑ X ∈ sl.filter (·.card = 2), X.card = 2 * (sl.filter (·.card = 2)).card := by
      rw [sum_congr rfl fun X hX => (mem_filter.1 hX).2, sum_const, smul_eq_mul, mul_comm]
    omega
  have hN2sum : N2a.card + N2n.card = (sl.filter (·.card = 2)).card := by
    have h1 : N2a = (sl.filter (·.card = 2)).filter (a ∈ ·) := by ext X; simp [N2a, and_assoc]
    have h2 : N2n = (sl.filter (·.card = 2)).filter (fun X => ¬ a ∈ X) := by
      ext X; simp [N2n, and_assoc]
    rw [h1, h2]; exact card_filter_add_not _ _
  have hNegSum : ∑ X ∈ Neg, f X =
      (∑ X ∈ N1, f X) - (N3.card : ℤ) - (N2a.card : ℤ) - 5 * (N2n.card : ℤ) := by
    have hNegU : Neg = N1 ∪ (N3 ∪ (N2a ∪ N2n)) := by
      ext X; simp only [Neg, N1, N3, N2a, N2n, mem_filter, mem_union]
      constructor
      · rintro ⟨hX, hf⟩
        have hpos : 1 ≤ X.card := card_pos.2 (nonempty_iff_ne_empty.2 fun h => h0nsl (h ▸ hX))
        simp only [f, hc] at hf
        by_cases h1 : X.card = 1
        · left; exact ⟨hX, h1⟩
        · by_cases haX : a ∈ X
          · simp only [haX, ↓reduceIte] at hf; right; right; left; exact ⟨hX, by omega, haX⟩
          · simp only [haX, ↓reduceIte] at hf
            by_cases h3 : X.card = 3
            · right; left; exact ⟨hX, h3, haX⟩
            · right; right; right; exact ⟨hX, by omega, haX⟩
      · rintro (⟨hX, h1⟩ | ⟨hX, h3, haX⟩ | ⟨hX, h2, haX⟩ | ⟨hX, h2, haX⟩)
        · exact ⟨hX, by simp only [f, hc, h1]; split_ifs <;> omega⟩
        · exact ⟨hX, by simp [f, hc, h3, haX]⟩
        · exact ⟨hX, by simp [f, hc, h2, haX]⟩
        · exact ⟨hX, by simp [f, hc, h2, haX]⟩
    have hd0 : Disjoint N1 (N3 ∪ (N2a ∪ N2n)) := disjoint_left.2 fun X h1 h2 => by
      simp only [N1, N3, N2a, N2n, mem_filter, mem_union] at h1 h2; omega
    have hd1 : Disjoint N3 (N2a ∪ N2n) := disjoint_left.2 fun X h1 h2 => by
      simp only [N3, N2a, N2n, mem_filter, mem_union] at h1 h2; omega
    have hd2 : Disjoint N2a N2n := disjoint_left.2 fun X h1 h2 =>
      (mem_filter.1 h2).2.2 (mem_filter.1 h1).2.2
    rw [hNegU, sum_union hd0, sum_union hd1, sum_union hd2]
    have s3 : ∑ X ∈ N3, f X = -(N3.card : ℤ) := by
      have hf3 : ∀ X ∈ N3, f X = -1 := fun X hX => by
        have := (mem_filter.1 hX).2; simp [f, hc, this.1, this.2]
      rw [sum_congr rfl hf3, sum_const, nsmul_eq_mul]; ring
    have s2a : ∑ X ∈ N2a, f X = -(N2a.card : ℤ) := by
      have hf2a : ∀ X ∈ N2a, f X = -1 := fun X hX => by
        have := (mem_filter.1 hX).2; simp [f, hc, this.1, this.2]
      rw [sum_congr rfl hf2a, sum_const, nsmul_eq_mul]; ring
    have s2n : ∑ X ∈ N2n, f X = -5 * (N2n.card : ℤ) := by
      have hf2n : ∀ X ∈ N2n, f X = -5 := fun X hX => by
        have := (mem_filter.1 hX).2; simp [f, hc, this.1, this.2]
      rw [sum_congr rfl hf2n, sum_const, nsmul_eq_mul]; ring
    linarith
  have hPos_ge : ∀ T ⊆ Pos, ∑ X ∈ T, f X ≤ ∑ X ∈ Pos, f X := fun T hT => by
    rw [← union_sdiff_of_subset hT, sum_union disjoint_sdiff]
    have hnn : 0 ≤ ∑ X ∈ Pos \ T, f X := sum_nonneg fun X hX => (mem_filter.1 (mem_sdiff.1 hX).1).2
    linarith
  have hSa_of_2 : N2n.card = 2 → S.erase a ∈ Pos ∧ f (S.erase a) = 3 := fun h2 => by
    obtain ⟨X, Y, hXY, hEq2⟩ := card_eq_two.1 h2
    have hX := mem_filter.1 (hEq2.symm ▸ (by simp : X ∈ ({X, Y} : Finset (Finset ℕ))))
    have hY := mem_filter.1 (hEq2.symm ▸ (by simp : Y ∈ ({X, Y} : Finset (Finset ℕ))))
    have hdXY : Disjoint X Y := hB2disj (mem_filter.2 ⟨hX.1, hX.2.1⟩) (mem_filter.2 ⟨hY.1,
        hY.2.1⟩) hXY
    have hXYU : X ∪ Y = S.erase a := eq_of_subset_of_card_le
      (union_subset (fun x hx => mem_erase.2 ⟨fun h => hX.2.2 (h ▸ hx),
          mem_powerset.1 (slice_subset_powerset ctx.F S K hX.1) hx⟩)
        (fun x hx => mem_erase.2 ⟨fun h => hY.2.2 (h ▸ hx),
          mem_powerset.1 (slice_subset_powerset ctx.F S K hY.1) hx⟩))
      (by rw [card_union_of_disjoint hdXY, hX.2.1, hY.2.1, card_erase_of_mem haS, hS])
    have hf3 : f (S.erase a) = 3 := by simp [f, hc, card_erase_of_mem haS, hS]
    exact ⟨mem_filter.2 ⟨hXYU ▸ slice_unionClosed ctx.closed S K X hX.1 Y hY.1, by omega⟩, hf3⟩
  have hS_ne_Sa : S ≠ S.erase a := fun h => (mem_erase.1 (h ▸ haS)).1 rfl
  by_cases hN1_0 : N1.card = 0
  · have hN1s : ∑ X ∈ N1, f X = 0 := by rw [card_eq_zero.1 hN1_0, sum_empty]
    by_cases hN2n2 : N2n.card = 2
    · obtain ⟨hSaP, hSaf⟩ := hSa_of_2 hN2n2
      have hPos14 : 14 ≤ ∑ Z ∈ Pos, f Z := by
        have hle := hPos_ge {S, S.erase a} (fun Z hZ => by
          simp only [mem_insert, mem_singleton] at hZ
          rcases hZ with rfl | rfl; exact mem_filter.2 ⟨hSmem, by omega⟩; exact hSaP)
        rw [sum_pair hS_ne_Sa] at hle; linarith
      linarith
    · have hPos11 : 11 ≤ ∑ Z ∈ Pos, f Z := by
        have hle := hPos_ge {S} (singleton_subset_iff.2 (mem_filter.2 ⟨hSmem, by omega⟩))
        rw [sum_singleton] at hle; linarith
      have hN2n1 : N2n.card ≤ 1 := by omega
      linarith
  · obtain ⟨X0, hX0eq⟩ := card_eq_one.1 (by omega : N1.card = 1)
    obtain ⟨hX0sl, hX0c⟩ := mem_filter.1 (hX0eq.symm ▸ mem_singleton_self X0 : X0 ∈ N1)
    obtain ⟨x0, rfl⟩ := card_eq_one.1 hX0c
    have hN1s : ∑ X ∈ N1, f X = f {x0} := by rw [hX0eq, sum_singleton]
    have hx0S : x0 ∈ S := mem_powerset.1 (slice_subset_powerset ctx.F S K hX0sl)
      (mem_singleton_self x0)
    rw [hSeq] at hx0S; simp only [mem_insert, mem_singleton] at hx0S
    by_cases hx0a : x0 = a
    · rw [hx0a] at hX0sl hN1s
      have hf0 : f {a} = -5 := by simp [f, hc]
      have hA1m : A₁ ∈ Pos := mem_filter.2 ⟨by
        simpa [union_eq_right.2 (singleton_subset_iff.2 ha1)] using
          slice_closed_with ctx.closed hA₁ hA1S hX0sl, by simp [f, hc, hc₁, ha1]⟩
      have hA2m : A₂ ∈ Pos := mem_filter.2 ⟨by
        simpa [union_eq_right.2 (singleton_subset_iff.2 ha2)] using
          slice_closed_with ctx.closed hA₂ hA2S hX0sl, by simp [f, hc, hc₂, ha2]⟩
      have hS_ne_1 : S ≠ A₁ := fun h => by rw [h, hc₁] at hS; omega
      have hS_ne_2 : S ≠ A₂ := fun h => by rw [h, hc₂] at hS; omega
      have hSa_ne_1 : S.erase a ≠ A₁ := fun h => (mem_erase.1 (h.symm ▸ ha1)).1 rfl
      have hSa_ne_2 : S.erase a ≠ A₂ := fun h => (mem_erase.1 (h.symm ▸ ha2)).1 rfl
      by_cases hN2n2 : N2n.card = 2
      · obtain ⟨hSaP, hSaf⟩ := hSa_of_2 hN2n2
        have hPos20 : 20 ≤ ∑ Z ∈ Pos, f Z := by
          have hle := hPos_ge {S, S.erase a, A₁, A₂} (fun Z hZ => by
            simp only [mem_insert, mem_singleton] at hZ
            rcases hZ with rfl | rfl | rfl | rfl
            · exact mem_filter.2 ⟨hSmem, by omega⟩
            · exact hSaP
            · exact hA1m
            · exact hA2m)
          rw [sum_insert (by simp [hS_ne_Sa, hS_ne_1, hS_ne_2]),
            sum_insert (by simp [hSa_ne_1, hSa_ne_2]), sum_pair h12] at hle
          have hf1 : f A₁ = 3 := by simp [f, hc, hc₁, ha1]
          have hf2 : f A₂ = 3 := by simp [f, hc, hc₂, ha2]
          linarith
        linarith
      · have hPos17 : 17 ≤ ∑ Z ∈ Pos, f Z := by
          have hle := hPos_ge {S, A₁, A₂} (fun Z hZ => by
            simp only [mem_insert, mem_singleton] at hZ
            rcases hZ with rfl | rfl | rfl
            · exact mem_filter.2 ⟨hSmem, by omega⟩
            · exact hA1m
            · exact hA2m)
          rw [sum_insert (by simp [hS_ne_1, hS_ne_2]), sum_pair h12] at hle
          have hf1 : f A₁ = 3 := by simp [f, hc, hc₁, ha1]
          have hf2 : f A₂ = 3 := by simp [f, hc, hc₂, ha2]
          linarith
        have hN2n1 : N2n.card ≤ 1 := by omega
        linarith
    · have hf0 : f {x0} = -9 := by simp [f, hc, Ne.symm hx0a]
      have hQ : ∃ Q₁ Q₂ : Finset ℕ, Q₁ ∈ Pos ∧ Q₂ ∈ Pos ∧ f Q₁ = 3 ∧ f Q₂ = 7 ∧
          S ≠ Q₁ ∧ S ≠ Q₂ ∧ Q₁ ≠ Q₂ ∧ S.erase a ≠ Q₁ ∧ S.erase a ≠ Q₂ := by
        have hbc_or_de : (x0 ∈ A₁ ∧ x0 ∉ A₂) ∨ (x0 ∈ A₂ ∧ x0 ∉ A₁) := by
          rcases hx0S with h | h | h | h | h <;> rw [h]
          · exact absurd h hx0a
          · left; refine ⟨hA1eq ▸ by simp, ?_⟩
            rw [hA2eq]; simp [hba, hdisj_bc_de b (by simp) d (by simp),
                hdisj_bc_de b (by simp) e₀ (by simp)]
          · left; refine ⟨hA1eq ▸ by simp, ?_⟩
            rw [hA2eq]; simp [hca, hdisj_bc_de c (by simp) d (by simp),
                hdisj_bc_de c (by simp) e₀ (by simp)]
          · right; refine ⟨hA2eq ▸ by simp, ?_⟩
            rw [hA1eq]; simp [hda, (hdisj_bc_de b (by simp) d (by simp)).symm,
                (hdisj_bc_de c (by simp) d (by simp)).symm]
          · right; refine ⟨hA2eq ▸ by simp, ?_⟩
            rw [hA1eq]; simp [hea, (hdisj_bc_de b (by simp) e₀ (by simp)).symm,
                (hdisj_bc_de c (by simp) e₀ (by simp)).symm]
        rcases hbc_or_de with ⟨hx1, hxn2⟩ | ⟨hx2, hxn1⟩
        · have hc4 : (insert x0 A₂).card = 4 := by rw [card_insert_of_notMem hxn2, hc₂]
          refine ⟨A₁, insert x0 A₂,
            mem_filter.2 ⟨(by simpa [union_eq_right.2 (singleton_subset_iff.2 hx1)] using
              slice_closed_with ctx.closed hA₁ hA1S hX0sl), by simp [f, hc, hc₁, ha1]⟩,
            mem_filter.2 ⟨(by simpa using slice_closed_with ctx.closed hA₂ hA2S hX0sl),
              by simp [f, hc, hc4, mem_insert_of_mem ha2]⟩,
            by simp [f, hc, hc₁, ha1], by simp [f, hc, hc4, mem_insert_of_mem ha2],
            fun h => by rw [h, hc₁] at hS; omega, fun h => by rw [h, hc4] at hS; omega,
            fun h => by rw [h, hc4] at hc₁; omega,
            fun h => (mem_erase.1 (h.symm ▸ ha1)).1 rfl,
            fun h => (mem_erase.1 (h.symm ▸ mem_insert_of_mem ha2)).1 rfl⟩
        · have hc4 : (insert x0 A₁).card = 4 := by rw [card_insert_of_notMem hxn1, hc₁]
          refine ⟨A₂, insert x0 A₁,
            mem_filter.2 ⟨(by simpa [union_eq_right.2 (singleton_subset_iff.2 hx2)] using
              slice_closed_with ctx.closed hA₂ hA2S hX0sl), by simp [f, hc, hc₂, ha2]⟩,
            mem_filter.2 ⟨(by simpa using slice_closed_with ctx.closed hA₁ hA1S hX0sl),
              by simp [f, hc, hc4, mem_insert_of_mem ha1]⟩,
            by simp [f, hc, hc₂, ha2], by simp [f, hc, hc4, mem_insert_of_mem ha1],
            fun h => by rw [h, hc₂] at hS; omega, fun h => by rw [h, hc4] at hS; omega,
            fun h => by rw [h, hc4] at hc₂; omega,
            fun h => (mem_erase.1 (h.symm ▸ ha2)).1 rfl,
            fun h => (mem_erase.1 (h.symm ▸ mem_insert_of_mem ha1)).1 rfl⟩
      obtain ⟨Q₁, Q₂, hQ1P, hQ2P, hQ1f, hQ2f, hSQ1, hSQ2, hQ12, hSaQ1, hSaQ2⟩ := hQ
      by_cases hN2n2 : N2n.card = 2
      · obtain ⟨hSaP, hSaf⟩ := hSa_of_2 hN2n2
        have hPos24 : 24 ≤ ∑ Z ∈ Pos, f Z := by
          have hle := hPos_ge {S, S.erase a, Q₁, Q₂} (fun Z hZ => by
            simp only [mem_insert, mem_singleton] at hZ
            rcases hZ with rfl | rfl | rfl | rfl
            · exact mem_filter.2 ⟨hSmem, by omega⟩
            · exact hSaP
            · exact hQ1P
            · exact hQ2P)
          rw [sum_insert (by simp [hS_ne_Sa, hSQ1, hSQ2]),
            sum_insert (by simp [hSaQ1, hSaQ2]), sum_pair hQ12] at hle; linarith
        linarith
      · have hPos21 : 21 ≤ ∑ Z ∈ Pos, f Z := by
          have hle := hPos_ge {S, Q₁, Q₂} (fun Z hZ => by
            simp only [mem_insert, mem_singleton] at hZ
            rcases hZ with rfl | rfl | rfl
            · exact mem_filter.2 ⟨hSmem, by omega⟩
            · exact hQ1P
            · exact hQ2P)
          rw [sum_insert (by simp [hSQ1, hSQ2]), sum_pair hQ12] at hle; linarith
        have hN2n1 : N2n.card ≤ 1 := by omega
        linarith

/-- **Bošnjak–Marković Lemma 3.5.** An 11-element counterexample contains no two distinct
3-element sets that intersect. -/
theorem no_two_triples_inter (ctx : BM11Ctx) {A₁ A₂ : Finset ℕ}
    (hA₁ : A₁ ∈ ctx.F) (hA₂ : A₂ ∈ ctx.F) (h12 : A₁ ≠ A₂)
    (hc₁ : A₁.card = 3) (hc₂ : A₂.card = 3) (hinter : (A₁ ∩ A₂).Nonempty) : False := by
  have hi1 : (A₁ ∩ A₂).card = 1 := by
    have := card_pos.2 hinter; have := ctx.card_inter_triples_le_one hA₁ hA₂ h12 hc₁ hc₂; omega
  obtain ⟨a, haEq⟩ := card_eq_one.1 hi1
  have ha1 : a ∈ A₁ := (mem_inter.1 (haEq.symm ▸ mem_singleton_self a)).1
  have ha2 : a ∈ A₂ := (mem_inter.1 (haEq.symm ▸ mem_singleton_self a)).2
  obtain ⟨b, c, hbc, hbcEq⟩ := card_eq_two.1 (by rw [card_erase_of_mem ha1,
      hc₁] : (A₁.erase a).card = 2)
  obtain ⟨d, e₀, hde, hdeEq⟩ := card_eq_two.1 (by rw [card_erase_of_mem ha2,
      hc₂] : (A₂.erase a).card = 2)
  have hbM : b ∈ A₁.erase a := hbcEq.symm ▸ (by simp : b ∈ ({b, c} : Finset ℕ))
  have hcM : c ∈ A₁.erase a := hbcEq.symm ▸ (by simp : c ∈ ({b, c} : Finset ℕ))
  have hdM : d ∈ A₂.erase a := hdeEq.symm ▸ (by simp : d ∈ ({d, e₀} : Finset ℕ))
  have heM : e₀ ∈ A₂.erase a := hdeEq.symm ▸ (by simp : e₀ ∈ ({d, e₀} : Finset ℕ))
  have hba : b ≠ a := (mem_erase.1 hbM).1; have hb1 : b ∈ A₁ := (mem_erase.1 hbM).2
  have hca : c ≠ a := (mem_erase.1 hcM).1; have hc1 : c ∈ A₁ := (mem_erase.1 hcM).2
  have hda : d ≠ a := (mem_erase.1 hdM).1; have hd2 : d ∈ A₂ := (mem_erase.1 hdM).2
  have hea : e₀ ≠ a := (mem_erase.1 heM).1; have he2 : e₀ ∈ A₂ := (mem_erase.1 heM).2
  have hdisj : ∀ x ∈ ({b, c} : Finset ℕ), ∀ y ∈ ({d, e₀} : Finset ℕ), x ≠ y := by
    intro x hx y hy hxy; subst hxy
    have hx1 : x ∈ A₁ := by simp only [mem_insert,
        mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hx2 : x ∈ A₂ := by simp only [mem_insert,
        mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption
    have hxa : x = a := mem_singleton.1 (haEq ▸ mem_inter.2 ⟨hx1, hx2⟩)
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> tauto
  have hbd := hdisj b (by simp) d (by simp); have hbe := hdisj b (by simp) e₀ (by simp)
  have hcd := hdisj c (by simp) d (by simp); have hce := hdisj c (by simp) e₀ (by simp)
  have hA1eq : A₁ = {a, b, c} := by rw [← insert_erase ha1, hbcEq]
  have hA2eq : A₂ = {a, d, e₀} := by rw [← insert_erase ha2, hdeEq]
  let e : Fin 5 → ℕ := ![a, b, c, d, e₀]
  have he : Function.Injective e := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  set S : Finset ℕ := univ.image e
  have hS : S.card = 5 := by rw [card_image_of_injective _ he, card_univ, Fintype.card_fin]
  have hSeq : S = {a, b, c, d, e₀} := by
    ext x; simp only [S, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  have hA1S : A₁ ⊆ S := by
    rw [hA1eq, hSeq]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  have hA2S : A₂ ⊆ S := by
    rw [hA2eq, hSeq]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  have hSF : S ∈ ctx.F := by
    have hU : A₁ ∪ A₂ = S := eq_of_subset_of_card_le (union_subset hA1S hA2S) (by
      have := card_union_add_card_inter A₁ A₂; omega)
    exact hU ▸ ctx.closed _ hA₁ _ hA₂
  have hSU : S ⊆ ground ctx.F := subset_ground hSF
  have hUScard : (ground ctx.F \ S).card = 6 := by
    rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card, hS]
  let wS : Fin 5 → ℕ := ![8, 4, 4, 4, 4]
  let w := mkWeight e wS 1
  have hwt : ∀ s : Finset (Fin 5), wt_l35 (encFin s) = ∑ i ∈ s, wS i :=
    Vaughan.sum_fin_eq_wt5 8 4 4 4 4
  have htotW : (∑ i : Fin 5, wS i) + (11 - 5) * 1 = 30 := by decide
  have hwt_pos : 0 < ∑ x ∈ ground ctx.F, w x := by
    rw [ctx.sum_mkWeight_ground he hSU wS 1, htotW]; omega
  have hcode1 : encFin (pullFin e A₁) = 7 := by
    have : A₁ = ({0, 1, 2} : Finset (Fin 5)).image e := by rw [hA1eq]; ext x; simp [e]
    rw [this, encFin_pullFin_image he]; decide
  have hcode2 : encFin (pullFin e A₂) = 25 := by
    have : A₂ = ({0, 3, 4} : Finset (Fin 5)).image e := by rw [hA2eq]; ext x; simp [e]
    rw [this, encFin_pullFin_image he]; decide
  have hcl7 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 7 ∈ ctx.sliceCodes e K := fun K =>
    hcode1 ▸ ctx.sliceCodes_closed_of_mem e K hA₁ hA1S
  have hcl25 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 25 ∈ ctx.sliceCodes e K := fun K =>
    hcode2 ▸ ctx.sliceCodes_closed_of_mem e K hA₂ hA2S
  have hshare : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ x ∈ ctx.sliceCodes e K, ((wt_l35 x : ℤ) - (15 - (K.card : ℤ))) := by
    intro K hK
    rw [ctx.sliceShare_eq_codes_sum he hSU wS 1 hK hwt, htotW]
    conv_rhs => rw [mul_sum]
    exact sum_congr rfl fun x _ => by push_cast; ring
  have hshareX : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ X ∈ slice ctx.F S K,
          ((4 * (X.card : ℤ) + if a ∈ X then 4 else 0) + (K.card : ℤ) - 15) := by
    intro K hK
    rw [ctx.sliceShare_eq_sum hSU w hK]
    conv_rhs => rw [mul_sum]
    have htot := ctx.sum_mkWeight_ground he hSU wS 1; rw [htotW] at htot
    refine sum_congr rfl fun X hX => ?_
    have hXS := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
    have hXsum : ∑ x ∈ X, (w x : ℤ) = 4 * (X.card : ℤ) + if a ∈ X then 4 else 0 := by
      have hterm : ∀ x ∈ X, (w x : ℤ) = 4 + if x = a then 4 else 0 := fun x hx => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 (hXS hx)
        simp only [w, mkWeight_apply he wS 1 i, wS]
        fin_cases i <;> simp [e, hba, hca, hda, hea]
      rw [sum_congr rfl hterm, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
      ring
    have hKsum : ∑ x ∈ K, (w x : ℤ) = (K.card : ℤ) := by
      have h1 : ∀ x ∈ K, (w x : ℤ) = 1 := fun x hx => by
        have hxn : x ∉ univ.image e := (mem_sdiff.1 (hK hx)).2
        simp [w, mkWeight_outside wS 1 hxn]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    have hUsum : ∑ x ∈ ground ctx.F, (w x : ℤ) = 30 := by rw [← Nat.cast_sum, htot]; rfl
    rw [hXsum, hKsum, hUsum]; ring
  have hk0 : -8 ≤ ctx.sliceShare S w ∅ := by
    rw [hshareX (empty_subset _)]
    set sl := slice ctx.F S ∅
    have hd0 : Disjoint (∅ : Finset ℕ) S := disjoint_empty_left S
    have hcore : ({∅, A₁, A₂, S} : Finset (Finset ℕ)) ⊆ sl := fun X hX => by
      simp only [mem_insert, mem_singleton] at hX; rw [mem_slice_iff_union hd0]
      rcases hX with rfl | rfl | rfl | rfl
      · exact ⟨empty_subset S, by simpa using ctx.empty_mem⟩
      · exact ⟨hA1S, by simpa using hA₁⟩
      · exact ⟨hA2S, by simpa using hA₂⟩
      · exact ⟨subset_rfl, by simpa using hSF⟩
    rw [← union_sdiff_of_subset hcore, sum_union disjoint_sdiff]
    have h0n1 : (∅ : Finset ℕ) ≠ A₁ := fun h => by rw [← h] at hc₁; simp at hc₁
    have h0n2 : (∅ : Finset ℕ) ≠ A₂ := fun h => by rw [← h] at hc₂; simp at hc₂
    have h0nS : (∅ : Finset ℕ) ≠ S := fun h => by rw [← h] at hS; simp at hS
    have h1nS : A₁ ≠ S := fun h => by rw [h, hS] at hc₁; omega
    have h2nS : A₂ ≠ S := fun h => by rw [h, hS] at hc₂; omega
    have haS : a ∈ S := hA1S ha1
    have hsumCore : ∑ X ∈ ({∅, A₁, A₂, S} : Finset (Finset ℕ)),
        ((4 * (X.card : ℤ) + if a ∈ X then 4 else 0) + ((∅ : Finset ℕ).card : ℤ) - 15) = -4 := by
      rw [sum_insert (by simp [h0n1, h0n2, h0nS]), sum_insert (by simp [h12, h1nS]),
        sum_insert (by simp [h2nS]), sum_singleton]
      simp [hc₁, hc₂, hS, ha1, ha2, haS]
    have hrest : 0 ≤ ∑ X ∈ sl \ {∅, A₁, A₂, S},
        ((4 * (X.card : ℤ) + if a ∈ X then 4 else 0) + ((∅ : Finset ℕ).card : ℤ) - 15) := by
      refine sum_nonneg fun X hX => ?_
      obtain ⟨hXsl, hXnC⟩ := mem_sdiff.1 hX
      obtain ⟨hXS, hXF0⟩ := (mem_slice_iff_union hd0).1 hXsl
      have hXF : X ∈ ctx.F := by simpa using hXF0
      have hXge3 := ctx.three_le_card hXF (fun h => hXnC (h ▸ by simp))
      by_cases h4 : 4 ≤ X.card
      · split_ifs <;> simp <;> omega
      · have hXc3 : X.card = 3 := by omega
        by_cases haX : a ∈ X
        · simp [haX, hXc3]
        · exfalso
          have hXsub : X ⊆ ({b, c, d, e₀} : Finset ℕ) := fun x hx => by
            have := hXS hx; rw [hSeq] at this; simp only [mem_insert, mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl | rfl
            · exact absurd hx haX
            · simp
            · simp
            · simp
            · simp
          have hbc_or_de : ({b, c} : Finset ℕ) ⊆ X ∨ ({d, e₀} : Finset ℕ) ⊆ X := by
            by_contra h; push Not at h
            have h1 : (X ∩ {b, c}).card ≤ 1 := by
              have hlt : (X ∩ {b, c}).card < ({b, c} : Finset ℕ).card := card_lt_card
                (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right,
                    fun heq => h.1 (heq ▸ inter_subset_left)⟩)
              rw [card_pair hbc] at hlt; omega
            have h2 : (X ∩ {d, e₀}).card ≤ 1 := by
              have hlt : (X ∩ {d, e₀}).card < ({d, e₀} : Finset ℕ).card := card_lt_card
                (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right,
                    fun heq => h.2 (heq ▸ inter_subset_left)⟩)
              rw [card_pair hde] at hlt; omega
            have hU : X ⊆ (X ∩ {b, c}) ∪ (X ∩ {d, e₀}) := fun x hx => by
              have := hXsub hx; simp only [mem_insert, mem_singleton] at this
              rcases this with rfl | rfl | rfl | rfl
              · exact mem_union_left _ (mem_inter.2 ⟨hx, by simp⟩)
              · exact mem_union_left _ (mem_inter.2 ⟨hx, by simp⟩)
              · exact mem_union_right _ (mem_inter.2 ⟨hx, by simp⟩)
              · exact mem_union_right _ (mem_inter.2 ⟨hx, by simp⟩)
            have := (card_le_card hU).trans (card_union_le _ _); omega
          rcases hbc_or_de with hsub | hsub
          · have hge2 : 2 ≤ (X ∩ A₁).card :=
              (by rw [card_pair hbc] : 2 ≤ ({b, c} : Finset ℕ).card).trans
              (card_le_card (subset_inter hsub (by
                rw [hA1eq]; intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp)))
            exact absurd (ctx.card_inter_triples_le_one hXF hA₁ (fun h => haX (h ▸ ha1)) hXc3 hc₁)
              (by omega)
          · have hge2 : 2 ≤ (X ∩ A₂).card :=
              (by rw [card_pair hde] : 2 ≤ ({d, e₀} : Finset ℕ).card).trans
              (card_le_card (subset_inter hsub (by
                rw [hA2eq]; intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp)))
            exact absurd (ctx.card_inter_triples_le_one hXF hA₂ (fun h => haX (h ▸ ha2)) hXc3 hc₂)
              (by omega)
    linarith
  have hk_ge : ∀ K ∈ ctx.F.image (· \ S),
      (K.card ≠ 0 → K.card ≠ 6 → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 6 → 8 ≤ ctx.sliceShare S w K) := by
    intro K hKB
    have hKsub : K ⊆ ground ctx.F \ S := ctx.base_subset_sdiff hKB
    have hKdS : Disjoint K S := disjoint_sdiff.symm.mono_left hKsub
    have hKdisj : ∀ i : Fin 5, e i ∉ K := fun i hi =>
      (mem_sdiff.1 (hKsub hi)).2 (mem_image.2 ⟨i, mem_univ i, rfl⟩)
    have hBlt := ctx.sliceCodes_lt e K; have hBne := ctx.sliceCodes_nonempty e hKB
    have hBuc := ctx.sliceCodes_unionClosed e K; have h7K := hcl7 K; have h25K := hcl25 K
    have hKle6 : K.card ≤ 6 := (card_le_card hKsub).trans hUScard.le
    refine ⟨fun hne0 hne6 => ?_, fun hc6 => ?_⟩
    · rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 ∨ K.card = 5 by omega) with
        hc | hc | hc | hc | hc
      · rw [hshareX hKsub]
        linarith [ctx.lemma35_k1_nonneg hS hSeq hA1eq hA2eq hSF hA₁ hA₂ hA1S hA2S hc₁ hc₂ hbc hde
            h12 hdisj hKB hKdS hc]
      · rw [hshareX hKsub]
        linarith [ctx.lemma35_k2_nonneg hS hSeq hA1eq hA2eq hSF hA₁ hA₂ hA1S hA2S hc₁ hc₂ h12 hba
            hca hda hea hdisj hKB hKdS hc]
      · rw [hshare hKsub, hc, show (15 : ℤ) - ((3 : ℕ) : ℤ) = 12 by norm_num]
        have hpos : 0 ≤ ∑ x ∈ ctx.sliceCodes e K, ((wt_l35 x : ℤ) - 12) := by
          refine l35_k3 hBlt hBne hBuc h7K h25K ?_
          have hset : ({1, 2, 4, 8, 16} : Finset ℕ) = univ.image (fun i : Fin 5 => 2 ^ i.val) := by
            decide
          rw [hset, ctx.card_pow2_filter_sliceCodes he hKdS]
          by_contra hgt
          obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq
            (by omega : 2 ≤ (univ.filter (fun i : Fin 5 => insert (e i) K ∈ ctx.F)).card)
          obtain ⟨i1, i2, h12i, rfl⟩ := card_eq_two.1 hTc
          have hf1 : insert (e i1) K ∈ ctx.F :=
            (mem_filter.1 (hTs (by simp : i1 ∈ ({i1, i2} : Finset (Fin 5))))).2
          have hf2 : insert (e i2) K ∈ ctx.F :=
            (mem_filter.1 (hTs (by simp : i2 ∈ ({i1, i2} : Finset (Fin 5))))).2
          have hneq : insert (e i1) K ≠ insert (e i2) K := fun heq => by
            rcases mem_insert.1 (heq ▸ mem_insert_self (e i1) K) with h | h
            · exact h12i (he h)
            · exact hKdisj i1 h
          have hge3 : 3 ≤ (insert (e i1) K ∩ insert (e i2) K).card :=
            hc ▸ card_le_card (subset_inter (subset_insert _ _) (subset_insert _ _))
          exact absurd (ctx.card_inter_quads_le_two hf1 hf2 hneq
            (by rw [card_insert_of_notMem (hKdisj i1), hc])
            (by rw [card_insert_of_notMem (hKdisj i2), hc])) (by omega)
        linarith
      · rw [hshare hKsub, hc, show (15 : ℤ) - ((4 : ℕ) : ℤ) = 11 by norm_num]
        linarith [l35_k4 hBlt hBne hBuc h7K h25K]
      · rw [hshare hKsub, hc, show (15 : ℤ) - ((5 : ℕ) : ℤ) = 10 by norm_num]
        linarith [l35_k5 hBlt hBne hBuc h7K h25K]
    · rw [hshare hKsub, hc6, show (15 : ℤ) - ((6 : ℕ) : ℤ) = 9 by norm_num]
      linarith [l35_k6 hBlt hBne hBuc h7K h25K]
  have hTop8 : 8 ≤ ctx.sliceShare S w (ground ctx.F \ S) :=
    (hk_ge (ground ctx.F \ S) (ctx.top_mem_bases S)).2 hUScard
  have hRest : ∀ K ∈ ctx.F.image (· \ S), K ≠ ∅ → K ≠ ground ctx.F \ S →
    K ∉ (∅ : Finset (Finset ℕ)) →
      0 ≤ ctx.sliceShare S w K := fun K hKB hne0 hneT _ => by
    have hKsub : K ⊆ ground ctx.F \ S := ctx.base_subset_sdiff hKB
    exact (hk_ge K hKB).1 (fun h => hne0 (card_eq_zero.1 h))
      (fun h => hneT (eq_of_subset_of_card_le hKsub (by omega)))
  have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w ∅ (cBad := 0) (by simp) hk0 hTop8
    (by simp) hRest
  exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by simp at hsum; omega)

end BM11Ctx

end BM11

end FranklHeightSix
