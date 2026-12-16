import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathProofs.FranklHeightSixRestrictions.HighMassLowCover

/-!
# High-mass bridge (Part 2b): coplanar near-covers and unconditional `t ≤ 19n` at `n ≥ 23,000`

Completes the `frankl-23000-high-mass.md` bridge:

1. `coplanar_cover_product_injection`: for two distinct rank-2 lines `H₁, H₂` inside a rank-3 plane
   `P`, if exterior blocks `B₁, B₂ ⊆ U \ P` cover `U \ P`, then intersecting the `H₁ ∪ B₁` class
   with the `H₂ ∪ B₂` class injects their Cartesian product into the residual class `R`.
2. Shared coplanar setup lemmas (`coplanar_partition`, `coplanar_excl_card`, `coplanar_excl_freq`,
   `coplanar_plane_ext_cap`, `coplanar_cross_ext_freq`, `coplanar_ext_total_freq`).
3. `two_coplanar_excluded_8841`: excludes two coplanar lines covering `> 0.8841 n` with both
   `< 0.865 n` (simultaneously closing Case 3.3 and Case 3.5).
4. `three_coplanar_all_large_excluded`: excludes three coplanar lines all `≥ 0.01 n` with
   `d ≤ 2434` (Case 3.4).
5. `four_coplanar_excluded`: excludes four coplanar lines all `≥ 71` with `d ≤ 2434` (Case 3.6).
6. **`isMinimum_high_mass_bound`**: unconditional high-mass bridge
   `FranklHeightSix.IsMinimum 6 F → 23000 ≤ (FranklHeightSix.ground F).card → F.card ≤ 38 * (FranklHeightSix.ground F).card`.
-/

namespace FranklHeightSixRestrictions

open Finset
open scoped BigOperators

namespace HighMassCoplanar

/-! ## Cover-product injection and shared coplanar partition infrastructure -/

/-- If `H₁, H₂` are subsets of `P` and `B₁, B₂ ⊆ U \ P` cover `U \ P`, then intersecting members of
`A₁ = {X ∈ G : X ∩ P = H₁}` containing `B₁` with members of `A₂ = {X ∈ G : X ∩ P = H₂}` containing
`B₂` injects their product into any `R_set` containing all such intersections. -/
theorem coplanar_cover_product_injection {α : Type*} [DecidableEq α]
    {G : Finset (Finset α)} {U P H₁ H₂ B₁ B₂ : Finset α}
    (hsubU : ∀ X ∈ G, X ⊆ U)
    {R_set : Finset (Finset α)}
    (hmapR : ∀ X₁ ∈ G.filter (fun X => X ∩ P = H₁), ∀ X₂ ∈ G.filter (fun X => X ∩ P = H₂),
      X₁ ∩ X₂ ∈ R_set)
    (hcov : U \ P ⊆ B₁ ∪ B₂) :
    let A₁ := G.filter (fun X => X ∩ P = H₁)
    let A₂ := G.filter (fun X => X ∩ P = H₂)
    (A₁.filter (B₁ ⊆ ·)).card * (A₂.filter (B₂ ⊆ ·)).card ≤ R_set.card := by
  dsimp only
  let C₁ := (G.filter (fun X => X ∩ P = H₁)).filter (B₁ ⊆ ·)
  let C₂ := (G.filter (fun X => X ∩ P = H₂)).filter (B₂ ⊆ ·)
  let dom := C₁ ×ˢ C₂
  let f : Finset α × Finset α → Finset α := fun p => p.1 ∩ p.2
  have hmaps : Set.MapsTo f (dom : Set (Finset α × Finset α)) (R_set : Set (Finset α)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hp)
    exact mem_coe.2 (hmapR p.1 (mem_filter.1 h1).1 p.2 (mem_filter.1 h2).1)
  have hinj : Set.InjOn f (dom : Set (Finset α × Finset α)) := by
    intro p hp q hq hEq
    dsimp only [f] at hEq
    obtain ⟨hp1, hp2⟩ := mem_product.1 (mem_coe.1 hp)
    obtain ⟨hq1, hq2⟩ := mem_product.1 (mem_coe.1 hq)
    have recon1 : ∀ X₁ ∈ C₁, ∀ X₂ ∈ C₂, X₁ = H₁ ∪ B₁ ∪ ((X₁ ∩ X₂) ∩ B₂) := by
      intro X₁ hX₁ X₂ hX₂
      obtain ⟨hA1, hB1⟩ := mem_filter.1 hX₁
      obtain ⟨hG1, hP1⟩ := mem_filter.1 hA1
      have hB2 : B₂ ⊆ X₂ := (mem_filter.1 hX₂).2
      ext z; simp only [mem_union, mem_inter]
      constructor
      · intro hz1
        by_cases hzP : z ∈ P
        · exact Or.inl (Or.inl (hP1 ▸ mem_inter.2 ⟨hz1, hzP⟩))
        · have hzE : z ∈ B₁ ∪ B₂ := hcov (mem_sdiff.2 ⟨hsubU X₁ hG1 hz1, hzP⟩)
          rcases mem_union.1 hzE with hzB1 | hzB2
          · exact Or.inl (Or.inr hzB1)
          · exact Or.inr ⟨⟨hz1, hB2 hzB2⟩, hzB2⟩
      · rintro ((hzH1 | hzB1) | ⟨⟨hz1, _⟩, _⟩)
        · exact (mem_inter.1 (hP1.symm ▸ hzH1)).1
        · exact hB1 hzB1
        · exact hz1
    have recon2 : ∀ X₁ ∈ C₁, ∀ X₂ ∈ C₂, X₂ = H₂ ∪ B₂ ∪ ((X₁ ∩ X₂) ∩ B₁) := by
      intro X₁ hX₁ X₂ hX₂
      obtain ⟨hA2, hB2⟩ := mem_filter.1 hX₂
      obtain ⟨hG2, hP2⟩ := mem_filter.1 hA2
      have hB1 : B₁ ⊆ X₁ := (mem_filter.1 hX₁).2
      ext z; simp only [mem_union, mem_inter]
      constructor
      · intro hz2
        by_cases hzP : z ∈ P
        · exact Or.inl (Or.inl (hP2 ▸ mem_inter.2 ⟨hz2, hzP⟩))
        · have hzE : z ∈ B₁ ∪ B₂ := hcov (mem_sdiff.2 ⟨hsubU X₂ hG2 hz2, hzP⟩)
          rcases mem_union.1 hzE with hzB1 | hzB2
          · exact Or.inr ⟨⟨hB1 hzB1, hz2⟩, hzB1⟩
          · exact Or.inl (Or.inr hzB2)
      · rintro ((hzH2 | hzB2) | ⟨⟨_, hz2⟩, _⟩)
        · exact (mem_inter.1 (hP2.symm ▸ hzH2)).1
        · exact hB2 hzB2
        · exact hz2
    have e1 : p.1 = q.1 := by rw [recon1 p.1 hp1 p.2 hp2, recon1 q.1 hq1 q.2 hq2, hEq]
    have e2 : p.2 = q.2 := by rw [recon2 p.1 hp1 p.2 hp2, recon2 q.1 hq1 q.2 hq2, hEq]
    exact Prod.ext e1 e2
  have hcard := card_le_card_of_injOn f hmaps hinj
  rwa [card_product] at hcard

section CoplanarSetup

variable {α : Type*} [DecidableEq α]
variable {G : Finset (Finset α)} {U P : Finset α} {t : ℕ}
variable {ℒ : Finset (Finset α)}

private theorem coplanar_line_trace_or_plane
    (hnorm : Normalized G U (chainRank G))
    (hP : P ∈ G) (hrP : chainRank G P = 3)
    {H : Finset α} (hHG : H ∈ G) (hrH : chainRank G H = 2) (hHP : H ⊆ P)
    {X : Finset α} (hXG : X ∈ G) (hHX : H ⊆ X) :
    P ⊆ X ∨ X ∩ P = H := by
  have hIG : X ∩ P ∈ G := hnorm.closed hXG hP
  have hHI : H ⊆ X ∩ P := subset_inter hHX hHP
  by_cases hEq : X ∩ P = H
  · exact Or.inr hEq
  · left
    have hr3 : 3 ≤ chainRank G (X ∩ P) := by
      have := hnorm.mono hHG hIG (Finset.ssubset_iff_subset_ne.2 ⟨hHI, Ne.symm hEq⟩)
      omega
    have hIP : X ∩ P = P := by
      by_contra hne
      have := hnorm.mono hIG hP (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, hne⟩)
      omega
    exact hIP ▸ inter_subset_left

private theorem coplanar_partition_eq
    (hnorm : Normalized G U (chainRank G))
    (hP : P ∈ G) (hrP : chainRank G P = 3)
    (hℒne : ℒ.Nonempty)
    (hℒ : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P) :
    let Pl := G.filter (P ⊆ ·)
    let R := G.filter (fun X => ∀ H ∈ ℒ, ¬ H ⊆ X)
    let A (H : Finset α) := G.filter (fun X => X ∩ P = H)
    G = Pl ∪ R ∪ ℒ.biUnion A ∧
      Disjoint Pl R ∧ Disjoint (Pl ∪ R) (ℒ.biUnion A) ∧
      (ℒ : Set (Finset α)).PairwiseDisjoint A := by
  dsimp only
  let Pl := G.filter (P ⊆ ·)
  let R := G.filter (fun X => ∀ H ∈ ℒ, ¬ H ⊆ X)
  let A (H : Finset α) := G.filter (fun X => X ∩ P = H)
  have hdisjA : (ℒ : Set (Finset α)).PairwiseDisjoint A := by
    intro H₁ _ H₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro X h1 h2
    exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have hdisjPR : Disjoint Pl R := by
    rw [disjoint_left]
    intro X hXP hXR
    obtain ⟨H₀, hH₀ℒ⟩ := hℒne
    exact (mem_filter.1 hXR).2 H₀ hH₀ℒ ((hℒ H₀ hH₀ℒ).2.2.trans (mem_filter.1 hXP).2)
  have hdisjPRA : Disjoint (Pl ∪ R) (ℒ.biUnion A) := by
    rw [disjoint_left]
    intro X hPR hBA
    rcases mem_biUnion.1 hBA with ⟨H, hHℒ, hXA⟩
    have hH := hℒ H hHℒ
    have hXP : X ∩ P = H := (mem_filter.1 hXA).2
    rcases mem_union.1 hPR with hXP' | hXR
    · have hPX : P ⊆ X := (mem_filter.1 hXP').2
      have hPEq : P = H := by rw [← hXP, inter_eq_right.2 hPX]
      rw [hPEq, hH.2.1] at hrP; omega
    · exact (mem_filter.1 hXR).2 H hHℒ (hXP ▸ inter_subset_left)
  have hEq : G = Pl ∪ R ∪ ℒ.biUnion A := by
    ext X
    simp only [mem_union, mem_biUnion]
    constructor
    · intro hXG
      by_cases hR : ∀ H ∈ ℒ, ¬ H ⊆ X
      · exact Or.inl (Or.inr (mem_filter.2 ⟨hXG, hR⟩))
      · push Not at hR
        obtain ⟨H, hHℒ, hHX⟩ := hR
        have hH := hℒ H hHℒ
        rcases coplanar_line_trace_or_plane hnorm hP hrP hH.1 hH.2.1 hH.2.2 hXG hHX with hPX | hEqH
        · exact Or.inl (Or.inl (mem_filter.2 ⟨hXG, hPX⟩))
        · exact Or.inr ⟨H, hHℒ, mem_filter.2 ⟨hXG, hEqH⟩⟩
    · rintro ((hXP | hXR) | ⟨H, _, hXA⟩)
      · exact (mem_filter.1 hXP).1
      · exact (mem_filter.1 hXR).1
      · exact (mem_filter.1 hXA).1
  exact ⟨hEq, hdisjPR, hdisjPRA, hdisjA⟩

/-- Exact partition count for coplanar lines in a rank-3 plane `P`. -/
theorem coplanar_partition
    (hnorm : Normalized G U (chainRank G)) (hGcard : G.card = 2 * t)
    (hP : P ∈ G) (hrP : chainRank G P = 3)
    (hℒne : ℒ.Nonempty)
    (hℒ : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P) :
    occurs G P + (G.filter (fun X => ∀ H ∈ ℒ, ¬ H ⊆ X)).card +
      ∑ H ∈ ℒ, (G.filter (fun X => X ∩ P = H)).card = 2 * t := by
  obtain ⟨hEq, hPR, hPRA, hA⟩ := coplanar_partition_eq hnorm hP hrP hℒne hℒ
  have hcard : G.card = occurs G P + (G.filter (fun X => ∀ H ∈ ℒ, ¬ H ⊆ X)).card +
      ∑ H ∈ ℒ, (G.filter (fun X => X ∩ P = H)).card := by
    conv_lhs => rw [hEq]
    rw [card_union_of_disjoint hPRA, card_union_of_disjoint hPR, card_biUnion hA]; rfl
  omega

/-- Intersecting members from two distinct trace classes `A(H₁)` and `A(H₂)` lands in `R`. -/
theorem coplanar_inter_mem_R
    (hnorm : Normalized G U (chainRank G))
    (hℒ : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P)
    {H₁ H₂ : Finset α} (h1ℒ : H₁ ∈ ℒ) (h2ℒ : H₂ ∈ ℒ) (hne : H₁ ≠ H₂)
    {X₁ X₂ : Finset α}
    (hX₁ : X₁ ∈ G.filter (fun X => X ∩ P = H₁))
    (hX₂ : X₂ ∈ G.filter (fun X => X ∩ P = H₂)) :
    X₁ ∩ X₂ ∈ G.filter (fun X => ∀ H ∈ ℒ, ¬ H ⊆ X) := by
  refine mem_filter.2 ⟨hnorm.closed (mem_filter.1 hX₁).1 (mem_filter.1 hX₂).1, fun H hHℒ hHsub => ?_⟩
  have h1 := hℒ H₁ h1ℒ
  have h2 := hℒ H₂ h2ℒ
  have hH := hℒ H hHℒ
  have hHP1 : H ⊆ H₁ := (mem_filter.1 hX₁).2 ▸ subset_inter (hHsub.trans inter_subset_left) hH.2.2
  have hHP2 : H ⊆ H₂ := (mem_filter.1 hX₂).2 ▸ subset_inter (hHsub.trans inter_subset_right) hH.2.2
  have e1 : H = H₁ := by
    by_contra hne1
    have := hnorm.mono hH.1 h1.1 (Finset.ssubset_iff_subset_ne.2 ⟨hHP1, hne1⟩); omega
  have e2 : H = H₂ := by
    by_contra hne2
    have := hnorm.mono hH.1 h2.1 (Finset.ssubset_iff_subset_ne.2 ⟨hHP2, hne2⟩); omega
  exact hne (e1.symm.trans e2)

/-- Lower bound on exclusive side `Excl(H) = H \ (ℒ.erase H).biUnion id`: at least `|H| - (|ℒ| - 1)`. -/
theorem coplanar_excl_card
    (hnorm : Normalized G U (chainRank G))
    (hℒ : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P ∧ ∀ x ∈ H, {x} ∈ G)
    {H : Finset α} (hHℒ : H ∈ ℒ) :
    H.card - (ℒ.card - 1) ≤ (H \ (ℒ.erase H).biUnion id).card := by
  have hH := hℒ H hHℒ
  have hI_le : (H ∩ (ℒ.erase H).biUnion id).card ≤ ℒ.card - 1 := by
    have hsub : H ∩ (ℒ.erase H).biUnion id ⊆ (ℒ.erase H).biUnion (fun H' => H ∩ H') := by
      intro x hx
      obtain ⟨hxH, hxB⟩ := mem_inter.1 hx
      rcases mem_biUnion.1 hxB with ⟨H', hH'e, hxH'⟩
      exact mem_biUnion.2 ⟨H', hH'e, mem_inter.2 ⟨hxH, hxH'⟩⟩
    calc (H ∩ (ℒ.erase H).biUnion id).card
        ≤ ∑ H' ∈ ℒ.erase H, (H ∩ H').card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _H' ∈ ℒ.erase H, 1 := by
          refine sum_le_sum fun H' hH'e => ?_
          have hne : H' ≠ H := (mem_erase.1 hH'e).1
          have hH' := hℒ H' (mem_of_mem_erase hH'e)
          have hnot : ¬ H ⊆ H' := fun hsub => by
            have := hnorm.mono hH.1 hH'.1 (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne.symm⟩); omega
          exact rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hH.1 hH.2.1
            (hnorm.closed hH.1 hH'.1) hH.2.2.2 hnot
      _ = (ℒ.erase H).card := by simp
      _ = ℒ.card - 1 := by rw [card_erase_of_mem hHℒ]
  have hs := card_sdiff_add_card_inter H ((ℒ.erase H).biUnion id)
  omega

/-- Exclusive-side half-frequency inequality for `H ∈ ℒ`:
`|Excl H| * t ≤ |Excl H| * occurs G P + |Excl H| * |A(H)| + |R|`. -/
theorem coplanar_excl_freq
    (hnorm : Normalized G U (chainRank G))
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hP : P ∈ G) (hrP : chainRank G P = 3)
    (hℒ : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P ∧ ∀ x ∈ H, {x} ∈ G)
    {H : Finset α} (hHℒ : H ∈ ℒ) :
    let Ex := H \ (ℒ.erase H).biUnion id
    Ex.card * t ≤ Ex.card * occurs G P + Ex.card * (G.filter (fun X => X ∩ P = H)).card +
      (G.filter (fun X => ∀ H' ∈ ℒ, ¬ H' ⊆ X)).card := by
  dsimp only
  let Ex := H \ (ℒ.erase H).biUnion id
  let Pl := G.filter (P ⊆ ·)
  let R := G.filter (fun X => ∀ H' ∈ ℒ, ¬ H' ⊆ X)
  let A (H' : Finset α) := G.filter (fun X => X ∩ P = H')
  have hH := hℒ H hHℒ
  have hExU : Ex ⊆ U := sdiff_subset.trans (hnorm.subset H hH.1)
  have hsum_lo : Ex.card * t ≤ ∑ X ∈ G, (Ex ∩ X).card := by
    rw [← point_double_count]
    calc Ex.card * t = ∑ _x ∈ Ex, t := by simp
      _ ≤ ∑ x ∈ Ex, pointOccurs G x := sum_le_sum fun x hx => ht_freq x (hExU hx)
  obtain ⟨hEq, hPR, hPRA, hA⟩ := coplanar_partition_eq hnorm hP hrP ⟨H, hHℒ⟩
    (fun H' hH' => ⟨(hℒ H' hH').1, (hℒ H' hH').2.1, (hℒ H' hH').2.2.1⟩)
  have hsplit : ∑ X ∈ G, (Ex ∩ X).card =
      ∑ X ∈ Pl, (Ex ∩ X).card + ∑ X ∈ R, (Ex ∩ X).card + ∑ H' ∈ ℒ, ∑ X ∈ A H', (Ex ∩ X).card := by
    conv_lhs => rw [hEq]
    rw [sum_union hPRA, sum_union hPR, sum_biUnion hA]
  have hPl : ∑ X ∈ Pl, (Ex ∩ X).card ≤ Ex.card * occurs G P := by
    calc ∑ X ∈ Pl, (Ex ∩ X).card ≤ ∑ _X ∈ Pl, Ex.card :=
          sum_le_sum fun X _ => card_le_card inter_subset_left
      _ = Ex.card * occurs G P := by rw [sum_const, smul_eq_mul, Nat.mul_comm]; rfl
  have hR : ∑ X ∈ R, (Ex ∩ X).card ≤ R.card := by
    calc ∑ X ∈ R, (Ex ∩ X).card ≤ ∑ _X ∈ R, 1 := by
          refine sum_le_sum fun X hXR => ?_
          have hle1 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hH.1 hH.2.1
            (hnorm.closed hH.1 (mem_filter.1 hXR).1) hH.2.2.2 ((mem_filter.1 hXR).2 H hHℒ)
          exact (card_le_card (inter_subset_inter sdiff_subset Subset.rfl)).trans hle1
      _ = R.card := by simp
  have hAsum : ∑ H' ∈ ℒ, ∑ X ∈ A H', (Ex ∩ X).card ≤ Ex.card * (A H).card := by
    have hother : ∀ H' ∈ ℒ, H' ≠ H → ∑ X ∈ A H', (Ex ∩ X).card = 0 := by
      intro H' hH'ℒ hne
      refine sum_eq_zero fun X hXA => ?_
      have h0 : Ex ∩ X = ∅ := by
        ext x; simp only [Ex, mem_inter, mem_sdiff, mem_biUnion, notMem_empty, iff_false]
        rintro ⟨⟨hxH, hnot⟩, hxX⟩
        have hxH' : x ∈ H' := (mem_filter.1 hXA).2 ▸ mem_inter.2 ⟨hxX, hH.2.2.1 hxH⟩
        exact hnot ⟨H', mem_erase.2 ⟨hne, hH'ℒ⟩, hxH'⟩
      simp [h0]
    rw [sum_eq_single H hother (fun h => False.elim (h hHℒ))]
    calc ∑ X ∈ A H, (Ex ∩ X).card ≤ ∑ _X ∈ A H, Ex.card :=
          sum_le_sum fun X _ => card_le_card inter_subset_left
      _ = Ex.card * (A H).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  change Ex.card * t ≤ Ex.card * occurs G P + Ex.card * (A H).card + R.card
  omega

/-- Exterior rank-4 cap above a rank-3 plane `P`: for `y ∈ U \ P`,
`|(G.filter (fun X => P ⊆ X ∧ y ∈ X))| ≤ |(U \ P)|`. -/
theorem coplanar_plane_ext_cap
    (hnorm : Normalized G U (chainRank G))
    (hP : P ∈ G) (hrP : chainRank G P = 3)
    {y : α} (hyE : y ∈ U \ P) :
    (G.filter (fun X => P ⊆ X ∧ y ∈ X)).card ≤ (U \ P).card := by
  have hyP : y ∉ P := (mem_sdiff.1 hyE).2
  by_cases hex : ∃ X ∈ G, insert y P ⊆ X
  · obtain ⟨C, hCG, hyPC, hleast⟩ := least_of_closed G hnorm.closed (insert y P) hex
    have hPC : P ⊆ C := (subset_insert y P).trans hyPC
    have hr4 : 4 ≤ chainRank G C := by
      have := hnorm.mono hP hCG (Finset.ssubset_iff_subset_ne.2 ⟨hPC, fun e => hyP (e ▸ hyPC (mem_insert_self y P))⟩)
      omega
    have hcap := card_fiber_le_of_rank_four G (G.filter (fun X => P ⊆ X ∧ y ∈ X)) hnorm.closed
      (chainRank G) hnorm.mono hnorm.top hCG hr4 (E := (U \ P).erase y)
      (fun X hX => by
        obtain ⟨hXG, hPX, hyX⟩ := mem_filter.1 hX
        have hCX := hleast X hXG (insert_subset_iff.2 ⟨hyX, hPX⟩)
        refine ⟨hXG, hCX, fun z hz => ?_⟩
        obtain ⟨hzX, hzC⟩ := mem_sdiff.1 hz
        exact mem_erase.2 ⟨fun e => hzC (e ▸ hyPC (mem_insert_self y P)),
          mem_sdiff.2 ⟨hnorm.subset X hXG hzX, fun hzP => hzC (hPC hzP)⟩⟩)
    rw [card_erase_of_mem hyE] at hcap
    have hpos : 1 ≤ (U \ P).card := card_pos.2 ⟨y, hyE⟩
    omega
  · push Not at hex
    have : (G.filter (fun X => P ⊆ X ∧ y ∈ X)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro X hXG ⟨hPX, hyX⟩; exact hex X hXG (insert_subset_iff.2 ⟨hyX, hPX⟩)
    omega

/-- Cross-pair exterior frequency lower bound for `H ∈ ℒ` and `y ∈ U \ P`:
`|Excl H| * |ℒ.biUnion id| ≤ |Excl H| * |U \ P| + |Excl H| * |{X ∈ A(H) : y ∈ X}| + |R|`. -/
theorem coplanar_cross_ext_freq
    (hnorm : Normalized G U (chainRank G))
    (hP : P ∈ G) (hrP : chainRank G P = 3)
    (hℒ : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P ∧ ∀ x ∈ H, {x} ∈ G)
    {H : Finset α} (hHℒ : H ∈ ℒ)
    {y : α} (hyE : y ∈ U \ P) :
    let Ex := H \ (ℒ.erase H).biUnion id
    Ex.card * (ℒ.biUnion id).card ≤
      Ex.card * (U \ P).card +
      Ex.card * (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card +
      (G.filter (fun X => ∀ H' ∈ ℒ, ¬ H' ⊆ X)).card := by
  dsimp only
  let Ex := H \ (ℒ.erase H).biUnion id
  let UL := ℒ.biUnion id
  let Pl := G.filter (P ⊆ ·)
  let R := G.filter (fun X => ∀ H' ∈ ℒ, ¬ H' ⊆ X)
  let A (H' : Finset α) := G.filter (fun X => X ∩ P = H')
  have hH := hℒ H hHℒ
  have hsingUL : ∀ z ∈ UL, ({z} : Finset α) ∈ G := by
    intro z hz
    rcases mem_biUnion.1 hz with ⟨H', hH'ℒ, hzH'⟩
    exact (hℒ H' hH'ℒ).2.2.2 z hzH'
  have hyUL : y ∉ UL := fun hy => by
    rcases mem_biUnion.1 hy with ⟨H', hH'ℒ, hyH'⟩
    exact (mem_sdiff.1 hyE).2 ((hℒ H' hH'ℒ).2.2.1 hyH')
  have hsum_lo : Ex.card * UL.card ≤ ∑ x ∈ Ex, occurs G {x, y} := by
    calc Ex.card * UL.card = ∑ _x ∈ Ex, UL.card := by simp
      _ ≤ ∑ x ∈ Ex, occurs G {x, y} := by
          refine sum_le_sum fun x hxEx => ?_
          have hxH : x ∈ H := (mem_sdiff.1 hxEx).1
          have hxUL : x ∈ UL := mem_biUnion.2 ⟨H, hHℒ, hxH⟩
          have hcp := HighMassLowCover.singletons_cross_pair_lower hnorm hsingUL
            (hnorm.subset H hH.1 hxH) (mem_sdiff.1 hyE).1
          rw [erase_eq_of_notMem (fun h => hyUL (mem_of_mem_erase h)), card_erase_of_mem hxUL] at hcp
          have hpos : 1 ≤ UL.card := card_pos.2 ⟨x, hxUL⟩
          omega
  have hrew : ∑ x ∈ Ex, occurs G {x, y} = ∑ X ∈ G, (if y ∈ X then (Ex ∩ X).card else 0) := by
    calc ∑ x ∈ Ex, occurs G {x, y}
        = ∑ x ∈ Ex, ∑ X ∈ G, (if x ∈ X ∧ y ∈ X then 1 else 0) := by
            refine sum_congr rfl fun x _ => ?_
            unfold occurs; rw [card_filter]
            refine sum_congr rfl fun X _ => by simp [insert_subset_iff]
      _ = ∑ X ∈ G, ∑ x ∈ Ex, (if x ∈ X ∧ y ∈ X then 1 else 0) := sum_comm
      _ = ∑ X ∈ G, (if y ∈ X then (Ex ∩ X).card else 0) := by
            refine sum_congr rfl fun X _ => ?_
            by_cases hyX : y ∈ X
            · simp [hyX]
            · simp [hyX]
  obtain ⟨hEq, hPR, hPRA, hA⟩ := coplanar_partition_eq hnorm hP hrP ⟨H, hHℒ⟩
    (fun H' hH' => ⟨(hℒ H' hH').1, (hℒ H' hH').2.1, (hℒ H' hH').2.2.1⟩)
  have hsplit : ∑ X ∈ G, (if y ∈ X then (Ex ∩ X).card else 0) =
      ∑ X ∈ Pl, (if y ∈ X then (Ex ∩ X).card else 0) +
      ∑ X ∈ R, (if y ∈ X then (Ex ∩ X).card else 0) +
      ∑ H' ∈ ℒ, ∑ X ∈ A H', (if y ∈ X then (Ex ∩ X).card else 0) := by
    conv_lhs => rw [hEq]
    rw [sum_union hPRA, sum_union hPR, sum_biUnion hA]
  have hPl : ∑ X ∈ Pl, (if y ∈ X then (Ex ∩ X).card else 0) ≤ Ex.card * (U \ P).card := by
    calc ∑ X ∈ Pl, (if y ∈ X then (Ex ∩ X).card else 0)
        ≤ ∑ X ∈ Pl, (if y ∈ X then Ex.card else 0) :=
          sum_le_sum fun X _ => by split_ifs <;> [exact card_le_card inter_subset_left; exact le_rfl]
      _ = (Pl.filter (y ∈ ·)).card * Ex.card := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
      _ = Ex.card * (G.filter (fun X => P ⊆ X ∧ y ∈ X)).card := by
          rw [Nat.mul_comm]
          exact congrArg (Ex.card * ·) (congrArg card (by ext X; simp only [Pl, mem_filter, and_assoc]))
      _ ≤ Ex.card * (U \ P).card := Nat.mul_le_mul_left _ (coplanar_plane_ext_cap hnorm hP hrP hyE)
  have hR : ∑ X ∈ R, (if y ∈ X then (Ex ∩ X).card else 0) ≤ R.card := by
    calc ∑ X ∈ R, (if y ∈ X then (Ex ∩ X).card else 0)
        ≤ ∑ _X ∈ R, 1 := by
          refine sum_le_sum fun X hXR => ?_
          split_ifs
          · have hle1 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hH.1 hH.2.1
              (hnorm.closed hH.1 (mem_filter.1 hXR).1) hH.2.2.2 ((mem_filter.1 hXR).2 H hHℒ)
            exact (card_le_card (inter_subset_inter sdiff_subset Subset.rfl)).trans hle1
          · omega
      _ = R.card := by simp
  have hAsum : ∑ H' ∈ ℒ, ∑ X ∈ A H', (if y ∈ X then (Ex ∩ X).card else 0) ≤
      Ex.card * (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card := by
    have hother : ∀ H' ∈ ℒ, H' ≠ H → ∑ X ∈ A H', (if y ∈ X then (Ex ∩ X).card else 0) = 0 := by
      intro H' hH'ℒ hne
      refine sum_eq_zero fun X hXA => ?_
      split_ifs
      · have h0 : Ex ∩ X = ∅ := by
          ext x; simp only [Ex, mem_inter, mem_sdiff, mem_biUnion, notMem_empty, iff_false]
          rintro ⟨⟨hxH, hnot⟩, hxX⟩
          have hxH' : x ∈ H' := (mem_filter.1 hXA).2 ▸ mem_inter.2 ⟨hxX, hH.2.2.1 hxH⟩
          exact hnot ⟨H', mem_erase.2 ⟨hne, hH'ℒ⟩, hxH'⟩
        simp [h0]
      · rfl
    rw [sum_eq_single H hother (fun h => False.elim (h hHℒ))]
    calc ∑ X ∈ A H, (if y ∈ X then (Ex ∩ X).card else 0)
        ≤ ∑ X ∈ A H, (if y ∈ X then Ex.card else 0) :=
          sum_le_sum fun X _ => by split_ifs <;> [exact card_le_card inter_subset_left; exact le_rfl]
      _ = ((A H).filter (y ∈ ·)).card * Ex.card := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
      _ = Ex.card * (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card := by
          rw [Nat.mul_comm]
          exact congrArg (Ex.card * ·) (congrArg card (by ext X; simp only [A, mem_filter, and_assoc]))
  change Ex.card * UL.card ≤ Ex.card * (U \ P).card +
    Ex.card * (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card + R.card
  omega

/-- Total exterior marginal across all trace classes `A(H)` (`H ∈ ℒ`) for `y ∈ U \ P`:
`t ≤ |U \ P| + |R| + ∑ H ∈ ℒ, |{X ∈ A(H) : y ∈ X}|`. -/
theorem coplanar_ext_total_freq
    (hnorm : Normalized G U (chainRank G))
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hP : P ∈ G) (hrP : chainRank G P = 3)
    (hℒne : ℒ.Nonempty)
    (hℒ : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P)
    {y : α} (hyE : y ∈ U \ P) :
    t ≤ (U \ P).card + (G.filter (fun X => ∀ H ∈ ℒ, ¬ H ⊆ X)).card +
      ∑ H ∈ ℒ, (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card := by
  let Pl := G.filter (P ⊆ ·)
  let R := G.filter (fun X => ∀ H ∈ ℒ, ¬ H ⊆ X)
  let A (H : Finset α) := G.filter (fun X => X ∩ P = H)
  obtain ⟨hEq, hPR, hPRA, hA⟩ := coplanar_partition_eq hnorm hP hrP hℒne hℒ
  have htot := ht_freq y (mem_sdiff.1 hyE).1
  have hrew : pointOccurs G y = ∑ X ∈ G, (if y ∈ X then 1 else 0) := by
    unfold pointOccurs; rw [card_filter]
  rw [hrew, hEq, sum_union hPRA, sum_union hPR, sum_biUnion hA] at htot
  have hPl : ∑ X ∈ Pl, (if y ∈ X then 1 else 0) ≤ (U \ P).card := by
    rw [← card_filter]
    have heq : Pl.filter (y ∈ ·) = G.filter (fun X => P ⊆ X ∧ y ∈ X) := by
      ext X; simp only [Pl, mem_filter, and_assoc]
    rw [heq]; exact coplanar_plane_ext_cap hnorm hP hrP hyE
  have hR : ∑ X ∈ R, (if y ∈ X then 1 else 0) ≤ R.card := by
    rw [← card_filter]; exact card_filter_le _ _
  have hAs : ∑ H ∈ ℒ, ∑ X ∈ A H, (if y ∈ X then 1 else 0) =
      ∑ H ∈ ℒ, (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card := by
    refine sum_congr rfl fun H _ => ?_
    rw [← card_filter]
    exact congrArg card (by ext X; simp only [A, mem_filter, and_assoc])
  have htot' : t ≤ (∑ X ∈ Pl, if y ∈ X then 1 else 0) + (∑ X ∈ R, if y ∈ X then 1 else 0) +
      ∑ H ∈ ℒ, ∑ X ∈ A H, if y ∈ X then 1 else 0 := htot
  change t ≤ (U \ P).card + R.card + ∑ H ∈ ℒ, (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card
  omega

/-- Top-block summary for a fixed-trace quotient `quotient_of_fixed_trace`: yields a block `T ⊆ U \ P`
maximizing frequency (`f = |{X ∈ A : T ⊆ X}|`), such that `s ≤ f`, every `y ∈ U \ P` has
`|{X ∈ A : y ∈ X}| ≤ f`, and every `y ∈ (U \ P) \ T` has `|{X ∈ A : y ∈ X}| + f ≤ |A| + |U \ P|`. -/
theorem quotient_top_block_summary
    (hnorm : Normalized G U (chainRank G))
    (hP : P ∈ G) (hH : H ∈ G) (hHP : H ⊆ P) (hrH : chainRank G H = 2)
    {s : ℕ} (hsE : (U \ P).card < s)
    (hfreq : ∀ y ∈ U \ P, s ≤ (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card) :
    let E := U \ P
    let A := G.filter (fun X => X ∩ P = H)
    ∃ T : Finset α,
      T.Nonempty ∧ T ⊆ E ∧
      s ≤ (A.filter (T ⊆ ·)).card ∧
      (∀ y ∈ E, (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card ≤ (A.filter (T ⊆ ·)).card) ∧
      (∀ y ∈ E \ T, (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card + (A.filter (T ⊆ ·)).card ≤ A.card + E.card) := by
  dsimp only
  set E := U \ P
  set A := G.filter (fun X => X ∩ P = H)
  obtain ⟨ℬ, D, hℬ_props, hℬ_disj, hℬ_biUnion, hℬ_card, hD_quot, hDcard, hDfreq, hDrecon, _⟩ :=
    quotient_of_fixed_trace hnorm hH hHP hrH hsE hfreq
  have hEne : E.Nonempty := by
    have hne : P ≠ U := fun e => hnorm.noTop (e ▸ hP)
    exact sdiff_nonempty.2 (fun hsub => hne (Subset.antisymm (hnorm.subset P hP) hsub))
  have hℬne : ℬ.Nonempty := by
    by_contra h0
    have hEq0 : ℬ = ∅ := not_nonempty_iff_eq_empty.1 h0
    rw [hEq0, biUnion_empty] at hℬ_biUnion
    exact hEne.ne_empty hℬ_biUnion.symm
  obtain ⟨T, hTℬ, hTmax⟩ := exists_max_image ℬ (pointOccurs D) hℬne
  have hT_props := hℬ_props T hTℬ
  obtain ⟨yT, hyT⟩ := hT_props.1
  have hTcard_eq : (A.filter (T ⊆ ·)).card = pointOccurs D T := by
    rw [hDfreq T hTℬ yT hyT]
    refine congrArg card (by
      ext X
      constructor
      · intro h
        obtain ⟨hXA, hTX⟩ := mem_filter.1 h
        exact mem_filter.2 ⟨hXA, hTX hyT⟩
      · intro h
        obtain ⟨hXA, hyTX⟩ := mem_filter.1 h
        refine mem_filter.2 ⟨hXA, ?_⟩
        obtain ⟨Y, hYD, hXeq⟩ := hDrecon X hXA
        have hyTH : yT ∉ H := fun h => (mem_sdiff.1 (hT_props.2.1 hyT)).2 (hHP h)
        rw [hXeq] at hyTX ⊢
        rcases mem_union.1 hyTX with h | h
        · exact False.elim (hyTH h)
        · rcases mem_biUnion.1 h with ⟨β, hβY, hyβ⟩
          have hEq : β = T := by
            by_contra hne
            exact disjoint_left.1 (hℬ_disj (mem_coe.2 (hD_quot.subset Y hYD hβY)) (mem_coe.2 hTℬ) hne) hyβ hyT
          exact (subset_biUnion_of_mem id (hEq ▸ hβY)).trans subset_union_right)
  have hfilt_eq : ∀ y, G.filter (fun X => X ∩ P = H ∧ y ∈ X) = A.filter (y ∈ ·) := fun y => by
    ext X; simp only [A, mem_filter, and_assoc]
  refine ⟨T, hT_props.1, hT_props.2.1, ?_, ?_, ?_⟩
  · rw [hTcard_eq]; exact hD_quot.freq T hTℬ
  · intro y hyE
    rw [hfilt_eq, hTcard_eq]
    have hyB : y ∈ ℬ.biUnion id := hℬ_biUnion.symm ▸ hyE
    rcases mem_biUnion.1 hyB with ⟨β, hβℬ, hyβ⟩
    rw [← hDfreq β hβℬ y hyβ]
    exact hTmax β hβℬ
  · intro y hyET
    rw [hfilt_eq, hTcard_eq]
    have hyE : y ∈ E := (mem_sdiff.1 hyET).1
    have hyTnot : y ∉ T := (mem_sdiff.1 hyET).2
    have hyB : y ∈ ℬ.biUnion id := hℬ_biUnion.symm ▸ hyE
    rcases mem_biUnion.1 hyB with ⟨β, hβℬ, hyβ⟩
    have hne : β ≠ T := fun e => hyTnot (e ▸ hyβ)
    rw [← hDfreq β hβℬ y hyβ]
    have hpair := hD_quot.pair_occurs_le hβℬ hTℬ hne
    have hU := card_union_add_card_inter (D.filter (β ∈ ·)) (D.filter (T ∈ ·))
    have hUle : (D.filter (β ∈ ·) ∪ D.filter (T ∈ ·)).card ≤ D.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hIeq : (D.filter (β ∈ ·) ∩ D.filter (T ∈ ·)).card = occurs D {β, T} := by
      unfold occurs; congr 1; ext X; simp only [mem_inter, mem_filter, insert_subset_iff, singleton_subset_iff]; tauto
    change _ = pointOccurs D β + pointOccurs D T at hU
    change pointOccurs D β + pointOccurs D T ≤ (G.filter (fun X => X ∩ P = H)).card + (U \ P).card
    omega

/-- Top-three-blocks summary for a `RankThreeQuotient D ℬ s` with `3 ≤ ℬ.card`: returns `B₁ ∈ ℬ`
with frequency `f₁`, `f₂` bounding all `β ≠ B₁`, and `B₃ ∈ ℬ` with frequency `f₃` such that
`f₁ + f₂ ≤ D.card + ℬ.card` and `3 * f₃ ≤ D.card + 3 * ℬ.card`. -/
theorem quotient_top_three_blocks {β : Type*} [DecidableEq β]
    {D : Finset (Finset β)} {ℬ : Finset β} {s : ℕ}
    (q : RankThreeQuotient D ℬ s) (h3 : 3 ≤ ℬ.card) :
    ∃ (B₁ B₃ : β) (f₂ : ℕ),
      B₁ ∈ ℬ ∧ B₃ ∈ ℬ ∧
      (∀ γ ∈ ℬ, pointOccurs D γ ≤ pointOccurs D B₁) ∧
      (∀ γ ∈ ℬ, γ ≠ B₁ → pointOccurs D γ ≤ f₂) ∧
      pointOccurs D B₁ + f₂ ≤ D.card + ℬ.card ∧
      3 * pointOccurs D B₃ ≤ D.card + 3 * ℬ.card := by
  have hℬne : ℬ.Nonempty := card_pos.1 (by omega)
  obtain ⟨B₁, hB₁, hmax1⟩ := exists_max_image ℬ (pointOccurs D) hℬne
  have h2ne : (ℬ.erase B₁).Nonempty := card_pos.1 (by rw [card_erase_of_mem hB₁]; omega)
  obtain ⟨B₂, hB₂e, hmax2⟩ := exists_max_image (ℬ.erase B₁) (pointOccurs D) h2ne
  have hB₂ : B₂ ∈ ℬ := mem_of_mem_erase hB₂e
  have hne12 : B₁ ≠ B₂ := (mem_erase.1 hB₂e).1.symm
  have h3ne : ((ℬ.erase B₁).erase B₂).Nonempty :=
    card_pos.1 (by rw [card_erase_of_mem hB₂e, card_erase_of_mem hB₁]; omega)
  obtain ⟨B₃, hB₃e, _⟩ := exists_max_image ((ℬ.erase B₁).erase B₂) (pointOccurs D) h3ne
  have hB₃e1 : B₃ ∈ ℬ.erase B₁ := mem_of_mem_erase hB₃e
  have hB₃ : B₃ ∈ ℬ := mem_of_mem_erase hB₃e1
  have hne23 : B₂ ≠ B₃ := (mem_erase.1 hB₃e).1.symm
  have hne13 : B₁ ≠ B₃ := (mem_erase.1 hB₃e1).1.symm
  have hpair12 : pointOccurs D B₁ + pointOccurs D B₂ ≤ D.card + ℬ.card := by
    have hp := q.pair_occurs_le hB₁ hB₂ hne12
    have hU := card_union_add_card_inter (D.filter (B₁ ∈ ·)) (D.filter (B₂ ∈ ·))
    have hUle : (D.filter (B₁ ∈ ·) ∪ D.filter (B₂ ∈ ·)).card ≤ D.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hIeq : (D.filter (B₁ ∈ ·) ∩ D.filter (B₂ ∈ ·)).card = occurs D {B₁, B₂} := by
      unfold occurs; congr 1; ext X; simp only [mem_inter, mem_filter, insert_subset_iff, singleton_subset_iff]; tauto
    change _ = pointOccurs D B₁ + pointOccurs D B₂ at hU
    omega
  have h3bonf : 3 * pointOccurs D B₃ ≤ D.card + 3 * ℬ.card := by
    let S3 : Finset β := {B₁, B₂, B₃}
    have hS3sub : S3 ⊆ ℬ := by
      intro x hx; simp only [S3, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hS3card : S3.card = 3 := by
      simp only [S3]
      rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
    have hm3 : ∀ γ ∈ S3, pointOccurs D B₃ ≤ pointOccurs D γ := by
      intro γ hγ; simp only [S3, mem_insert, mem_singleton] at hγ
      rcases hγ with rfl | rfl | rfl
      · exact hmax1 B₃ hB₃
      · exact hmax2 B₃ hB₃e1
      · exact le_rfl
    have hbf := q.bonferroni_blocks hS3sub hm3
    rw [hS3card] at hbf
    have hc3 : (3 : ℕ).choose 2 = 3 := by decide
    rw [hc3] at hbf; exact hbf
  refine ⟨B₁, B₃, pointOccurs D B₂, hB₁, hB₃, hmax1, fun γ hγ hne => hmax2 γ (mem_erase.2 ⟨hne, hγ⟩),
    hpair12, h3bonf⟩

end CoplanarSetup

/-! ## Case 3.3 & Case 3.5 combined: two coplanar lines covering `> 0.8841 n` -/

private theorem two_coplanar_bounds
    {G : Finset (Finset ℕ)} {U P H₁ H₂ : Finset ℕ} {t : ℕ}
    (hnorm : Normalized G U (chainRank G))
    (hGcard : G.card = 2 * t)
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hn : 23000 ≤ U.card)
    (hP : P ∈ G) (hrP : chainRank G P = 3)
    (hH₁ : H₁ ∈ G) (hr₁ : chainRank G H₁ = 2) (h1P : H₁ ⊆ P) (hs₁ : ∀ x ∈ H₁, {x} ∈ G)
    (hH₂ : H₂ ∈ G) (hr₂ : chainRank G H₂ = 2) (h2P : H₂ ⊆ P) (hs₂ : ∀ x ∈ H₂, {x} ∈ G)
    (hne : H₁ ≠ H₂)
    (hle12 : H₁.card ≤ H₂.card)
    (hlt2 : 1000 * H₂.card < 865 * U.card)
    (hu8841 : 8841 * U.card < 10000 * (H₁ ∪ H₂).card) :
    let ℒ : Finset (Finset ℕ) := {H₁, H₂}
    let R := G.filter (fun X => ∀ H ∈ ℒ, ¬ H ⊆ X)
    let A₁ := G.filter (fun X => X ∩ P = H₁)
    let A₂ := G.filter (fun X => X ∩ P = H₂)
    10000 * (U \ P).card < 1159 * U.card ∧
      (R.card : ℝ) < (6751 / 1000000 : ℝ) * (U.card : ℝ) ^ 2 ∧
      (A₁.card : ℝ) ≤ (t : ℝ) - (R.card : ℝ) + (16 / 1000 : ℝ) * (U.card : ℝ) ∧
      (A₂.card : ℝ) ≤ (t : ℝ) - (R.card : ℝ) + (355 / 1000 : ℝ) * (U.card : ℝ) ∧
      (∀ y ∈ U \ P, 413 * U.card / 1000 + 1 ≤ (G.filter (fun X => X ∩ P = H₁ ∧ y ∈ X)).card) ∧
      (∀ y ∈ U \ P, 752 * U.card / 1000 + 1 ≤ (G.filter (fun X => X ∩ P = H₂ ∧ y ∈ X)).card) := by
  classical
  dsimp only
  let ℒ : Finset (Finset ℕ) := {H₁, H₂}
  have hℒ_props : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P ∧ ∀ x ∈ H, {x} ∈ G := by
    intro H hH; simp only [ℒ, mem_insert, mem_singleton] at hH
    rcases hH with rfl | rfl
    · exact ⟨hH₁, hr₁, h1P, hs₁⟩
    · exact ⟨hH₂, hr₂, h2P, hs₂⟩
  have hℒ_sub : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P :=
    fun H hH => ⟨(hℒ_props H hH).1, (hℒ_props H hH).2.1, (hℒ_props H hH).2.2.1⟩
  have h1ℒ : H₁ ∈ ℒ := mem_insert_self H₁ _
  have h2ℒ : H₂ ∈ ℒ := by simp [ℒ]
  have hUL : ℒ.biUnion id = H₁ ∪ H₂ := by simp [ℒ]
  have hℒcard : ℒ.card = 2 := card_pair hne
  set E := U \ P with hE_def
  set s := E.card with hs_def
  set p := occurs G P with hp_def
  set R := G.filter (fun X => ∀ H ∈ ℒ, ¬ H ⊆ X) with hR_def
  set r := R.card with hr_def
  set A₁ := G.filter (fun X => X ∩ P = H₁) with hA₁_def
  set A₂ := G.filter (fun X => X ∩ P = H₂) with hA₂_def
  set e₁ := (H₁ \ (ℒ.erase H₁).biUnion id).card with he₁_def
  set e₂ := (H₂ \ (ℒ.erase H₂).biUnion id).card with he₂_def
  -- Partition `p + r + a₁ + a₂ = 2 * t`.
  have hpart : p + r + (A₁.card + A₂.card) = 2 * t := by
    have hp := coplanar_partition hnorm hGcard hP hrP ⟨H₁, h1ℒ⟩ hℒ_sub
    rw [sum_pair hne] at hp
    exact hp
  -- Sizes of `s`, `e₁`, `e₂`.
  have hs_le_d : s ≤ (U \ (H₁ ∪ H₂)).card :=
    card_le_card (sdiff_subset_sdiff Subset.rfl (union_subset h1P h2P))
  have hd_eq : (U \ (H₁ ∪ H₂)).card + (H₁ ∪ H₂).card = U.card :=
    card_sdiff_add_card_eq_card (union_subset (hnorm.subset H₁ hH₁) (hnorm.subset H₂ hH₂))
  have hs_frac : 10000 * s < 1159 * U.card := by omega
  have hinter1 : (H₁ ∩ H₂).card ≤ 1 := by
    have hnot : ¬ H₁ ⊆ H₂ := fun hsub => by
      have := hnorm.mono hH₁ hH₂ (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩); omega
    exact rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hH₁ hr₁ (hnorm.closed hH₁ hH₂) hs₁ hnot
  have hcu := card_union_add_card_inter H₁ H₂
  have he1_ge : H₁.card - 1 ≤ e₁ := by
    have := coplanar_excl_card hnorm hℒ_props h1ℒ; rw [hℒcard] at this; exact this
  have he2_ge : H₂.card - 1 ≤ e₂ := by
    have := coplanar_excl_card hnorm hℒ_props h2ℒ; rw [hℒcard] at this; exact this
  have he1_lo : 1905 * U.card < 100000 * e₁ := by omega
  have he2_lo : 442 * U.card < 1000 * e₂ := by omega
  -- Exclusive-side inequalities and upper bound on `p ≤ B(s)` and `r`.
  have hexcl1 : e₁ * t ≤ e₁ * p + e₁ * A₁.card + r := coplanar_excl_freq hnorm ht_freq hP hrP hℒ_props h1ℒ
  have hexcl2 : e₂ * t ≤ e₂ * p + e₂ * A₂.card + r := coplanar_excl_freq hnorm ht_freq hP hrP hℒ_props h2ℒ
  have hp_B : p ≤ 1 + s + s.choose 2 :=
    card_fiber_le_B_of_rank_three hnorm.closed hnorm.subset hnorm.mono hnorm.top hP (by omega)
  have h2p : 2 * p ≤ s * s + s + 2 := by
    have h2 := two_mul_choose_two s
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · simp [h0] at hp_B ⊢; omega
    · zify [hpos] at h2 hp_B ⊢; nlinarith only [h2, hp_B]
  -- Cast to `ℝ` for clean rational bounds on `r`, `M₁ = r/e₁`, `M₂ = r/e₂`.
  have hn23 : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
  have hsr : (s : ℝ) < (1159 / 10000 : ℝ) * (U.card : ℝ) := by
    have : 10000 * (s : ℝ) < 1159 * (U.card : ℝ) := by exact_mod_cast hs_frac
    linarith
  have he1r : (1905 / 100000 : ℝ) * (U.card : ℝ) < (e₁ : ℝ) := by
    have : 1905 * (U.card : ℝ) < 100000 * (e₁ : ℝ) := by exact_mod_cast he1_lo
    linarith
  have he2r : (442 / 1000 : ℝ) * (U.card : ℝ) < (e₂ : ℝ) := by
    have : 442 * (U.card : ℝ) < 1000 * (e₂ : ℝ) := by exact_mod_cast he2_lo
    linarith
  have he1_pos : (0 : ℝ) < (e₁ : ℝ) := by linarith
  have he2_pos : (0 : ℝ) < (e₂ : ℝ) := by linarith
  set M₁ : ℝ := (r : ℝ) / (e₁ : ℝ)
  set M₂ : ℝ := (r : ℝ) / (e₂ : ℝ)
  have hside1_r : (t : ℝ) ≤ (p : ℝ) + (A₁.card : ℝ) + M₁ := by
    have h1 : (e₁ : ℝ) * (t : ℝ) ≤ (e₁ : ℝ) * (p : ℝ) + (e₁ : ℝ) * (A₁.card : ℝ) + (r : ℝ) := by
      exact_mod_cast hexcl1
    have hM : (e₁ : ℝ) * M₁ = (r : ℝ) := mul_div_cancel₀ _ (ne_of_gt he1_pos)
    nlinarith only [h1, hM, he1_pos]
  have hside2_r : (t : ℝ) ≤ (p : ℝ) + (A₂.card : ℝ) + M₂ := by
    have h2 : (e₂ : ℝ) * (t : ℝ) ≤ (e₂ : ℝ) * (p : ℝ) + (e₂ : ℝ) * (A₂.card : ℝ) + (r : ℝ) := by
      exact_mod_cast hexcl2
    have hM : (e₂ : ℝ) * M₂ = (r : ℝ) := mul_div_cancel₀ _ (ne_of_gt he2_pos)
    nlinarith only [h2, hM, he2_pos]
  have hpart_r : (p : ℝ) + (r : ℝ) + (A₁.card : ℝ) + (A₂.card : ℝ) = 2 * (t : ℝ) := by
    have : ((p + r + (A₁.card + A₂.card) : ℕ) : ℝ) = ((2 * t : ℕ) : ℝ) := by exact_mod_cast hpart
    push_cast at this; linarith
  have hpr_ineq : (r : ℝ) ≤ (p : ℝ) + M₁ + M₂ := by linarith
  have hinv_sum : 1 / (e₁ : ℝ) + 1 / (e₂ : ℝ) < (24 / 10000 : ℝ) := by
    have i1 : 1 / (e₁ : ℝ) < 1 / ((1905 / 100000 : ℝ) * 23000) :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have i2 : 1 / (e₂ : ℝ) < 1 / ((442 / 1000 : ℝ) * 23000) :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  have hp_r : (p : ℝ) < (672 / 100000 : ℝ) * (U.card : ℝ) ^ 2 := by
    have h2pr : 2 * (p : ℝ) ≤ (s : ℝ) ^ 2 + (s : ℝ) + 2 := by
      have : ((2 * p : ℕ) : ℝ) ≤ ((s * s + s + 2 : ℕ) : ℝ) := by exact_mod_cast h2p
      push_cast at this; nlinarith only [this]
    have hsnn : (0 : ℝ) ≤ (s : ℝ) := by positivity
    have hs2 : (s : ℝ) ^ 2 < (1159 / 10000 : ℝ) ^ 2 * (U.card : ℝ) ^ 2 := by
      nlinarith only [hsr, hsnn, hn23]
    nlinarith only [h2pr, hs2, hsr, hn23]
  have hr_r : (r : ℝ) < (6751 / 1000000 : ℝ) * (U.card : ℝ) ^ 2 := by
    have hrew : M₁ + M₂ = (r : ℝ) * (1 / (e₁ : ℝ) + 1 / (e₂ : ℝ)) := by simp only [M₁, M₂]; ring
    have hrnn : (0 : ℝ) ≤ (r : ℝ) := by positivity
    have h1 : (9976 / 10000 : ℝ) * (r : ℝ) ≤ (p : ℝ) := by nlinarith only [hpr_ineq, hrew, hinv_sum, hrnn]
    nlinarith only [h1, hp_r]
  have hM1_r : M₁ < (355 / 1000 : ℝ) * (U.card : ℝ) := by
    rw [div_lt_iff₀ he1_pos]
    nlinarith only [hr_r, he1r, hn23]
  have hM2_r : M₂ < (16 / 1000 : ℝ) * (U.card : ℝ) := by
    rw [div_lt_iff₀ he2_pos]
    nlinarith only [hr_r, he2r, hn23]
  -- Exterior frequency lower bounds for `A₁` (`s₁ > 0.413 n`) and `A₂` (`s₂ > 0.752 n`).
  let s₁ : ℕ := 413 * U.card / 1000 + 1
  let s₂ : ℕ := 752 * U.card / 1000 + 1
  have hur : (8841 / 10000 : ℝ) * (U.card : ℝ) < ((H₁ ∪ H₂).card : ℝ) := by
    have : 8841 * (U.card : ℝ) < 10000 * ((H₁ ∪ H₂).card : ℝ) := by exact_mod_cast hu8841
    linarith
  have hfreq1 : ∀ y ∈ E, s₁ ≤ (G.filter (fun X => X ∩ P = H₁ ∧ y ∈ X)).card := by
    intro y hyE
    have hcr := coplanar_cross_ext_freq hnorm hP hrP hℒ_props h1ℒ hyE
    rw [hUL] at hcr
    have hcr_r : (e₁ : ℝ) * ((H₁ ∪ H₂).card : ℝ) ≤
        (e₁ : ℝ) * (s : ℝ) + (e₁ : ℝ) * ((G.filter (fun X => X ∩ P = H₁ ∧ y ∈ X)).card : ℝ) + (r : ℝ) := by
      exact_mod_cast hcr
    have hM : (e₁ : ℝ) * M₁ = (r : ℝ) := mul_div_cancel₀ _ (ne_of_gt he1_pos)
    have hfy_r : (4132 / 10000 : ℝ) * (U.card : ℝ) < ((G.filter (fun X => X ∩ P = H₁ ∧ y ∈ X)).card : ℝ) := by
      nlinarith only [hcr_r, hM, he1_pos, hur, hsr, hM1_r]
    have hs1_r : (s₁ : ℝ) ≤ (413 / 1000 : ℝ) * (U.card : ℝ) + 1 := by
      have hdiv : (413 * U.card / 1000) * 1000 ≤ 413 * U.card := Nat.div_mul_le_self _ _
      have hr : (((413 * U.card / 1000) * 1000 : ℕ) : ℝ) ≤ ((413 * U.card : ℕ) : ℝ) := by exact_mod_cast hdiv
      push_cast at hr
      have : (s₁ : ℝ) = ((413 * U.card / 1000 : ℕ) : ℝ) + 1 := by simp [s₁]
      linarith
    have hlt : (s₁ : ℝ) < ((G.filter (fun X => X ∩ P = H₁ ∧ y ∈ X)).card : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hlt)
  have hfreq2 : ∀ y ∈ E, s₂ ≤ (G.filter (fun X => X ∩ P = H₂ ∧ y ∈ X)).card := by
    intro y hyE
    have hcr := coplanar_cross_ext_freq hnorm hP hrP hℒ_props h2ℒ hyE
    rw [hUL] at hcr
    have hcr_r : (e₂ : ℝ) * ((H₁ ∪ H₂).card : ℝ) ≤
        (e₂ : ℝ) * (s : ℝ) + (e₂ : ℝ) * ((G.filter (fun X => X ∩ P = H₂ ∧ y ∈ X)).card : ℝ) + (r : ℝ) := by
      exact_mod_cast hcr
    have hM : (e₂ : ℝ) * M₂ = (r : ℝ) := mul_div_cancel₀ _ (ne_of_gt he2_pos)
    have hfy_r : (7522 / 10000 : ℝ) * (U.card : ℝ) < ((G.filter (fun X => X ∩ P = H₂ ∧ y ∈ X)).card : ℝ) := by
      nlinarith only [hcr_r, hM, he2_pos, hur, hsr, hM2_r]
    have hs2_r : (s₂ : ℝ) ≤ (752 / 1000 : ℝ) * (U.card : ℝ) + 1 := by
      have hdiv : (752 * U.card / 1000) * 1000 ≤ 752 * U.card := Nat.div_mul_le_self _ _
      have hr : (((752 * U.card / 1000) * 1000 : ℕ) : ℝ) ≤ ((752 * U.card : ℕ) : ℝ) := by exact_mod_cast hdiv
      push_cast at hr
      have : (s₂ : ℝ) = ((752 * U.card / 1000 : ℕ) : ℝ) + 1 := by simp [s₂]
      linarith
    have hlt : (s₂ : ℝ) < ((G.filter (fun X => X ∩ P = H₂ ∧ y ∈ X)).card : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hlt)
  refine ⟨hs_frac, hr_r, ?_, ?_, hfreq1, hfreq2⟩
  · linarith only [hside2_r, hpart_r, hM2_r]
  · linarith only [hside1_r, hpart_r, hM1_r]

private theorem two_coplanar_excluded_ordered
    {G : Finset (Finset ℕ)} {U P H₁ H₂ : Finset ℕ} {t : ℕ}
    (hnorm : Normalized G U (chainRank G))
    (hGcard : G.card = 2 * t)
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hn : 23000 ≤ U.card)
    (hP : P ∈ G) (hrP : chainRank G P = 3)
    (hH₁ : H₁ ∈ G) (hr₁ : chainRank G H₁ = 2) (h1P : H₁ ⊆ P) (hs₁ : ∀ x ∈ H₁, {x} ∈ G)
    (hH₂ : H₂ ∈ G) (hr₂ : chainRank G H₂ = 2) (h2P : H₂ ⊆ P) (hs₂ : ∀ x ∈ H₂, {x} ∈ G)
    (hne : H₁ ≠ H₂)
    (hle12 : H₁.card ≤ H₂.card)
    (hlt2 : 1000 * H₂.card < 865 * U.card)
    (hu8841 : 8841 * U.card < 10000 * (H₁ ∪ H₂).card) :
    False := by
  classical
  let ℒ : Finset (Finset ℕ) := {H₁, H₂}
  have hℒ_sub : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P := by
    intro H hH; simp only [ℒ, mem_insert, mem_singleton] at hH
    rcases hH with rfl | rfl
    · exact ⟨hH₁, hr₁, h1P⟩
    · exact ⟨hH₂, hr₂, h2P⟩
  have h1ℒ : H₁ ∈ ℒ := mem_insert_self H₁ _
  have h2ℒ : H₂ ∈ ℒ := by simp [ℒ]
  obtain ⟨hs_frac, hr_r, ha1_up, ha2_up, hfreq1, hfreq2⟩ :=
    two_coplanar_bounds hnorm hGcard ht_freq hn hP hrP hH₁ hr₁ h1P hs₁ hH₂ hr₂ h2P hs₂ hne hle12 hlt2 hu8841
  set E := U \ P with hE_def
  set s := E.card with hs_def
  set R := G.filter (fun X => ∀ H ∈ ℒ, ¬ H ⊆ X) with hR_def
  set r := R.card with hr_def
  set A₁ := G.filter (fun X => X ∩ P = H₁) with hA₁_def
  set A₂ := G.filter (fun X => X ∩ P = H₂) with hA₂_def
  let s₁ : ℕ := 413 * U.card / 1000 + 1
  let s₂ : ℕ := 752 * U.card / 1000 + 1
  have hn23 : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
  have hsr : (s : ℝ) < (1159 / 10000 : ℝ) * (U.card : ℝ) := by
    have : 10000 * (s : ℝ) < 1159 * (U.card : ℝ) := by exact_mod_cast hs_frac
    linarith
  -- Build both rank-3 block quotients via `quotient_of_fixed_trace`.
  have hs1E : s < s₁ := by dsimp only [s₁]; omega
  have hs2E : s < s₂ := by dsimp only [s₂]; omega
  obtain ⟨ℬ₁, D₁, hℬ₁_props, hℬ₁_disj, hℬ₁_biU, hℬ₁_card, hD₁_quot, hD₁card, hD₁freq, hD₁recon, _⟩ :=
    quotient_of_fixed_trace hnorm hH₁ h1P hr₁ hs1E hfreq1
  obtain ⟨ℬ₂, D₂, hℬ₂_props, hℬ₂_disj, hℬ₂_biU, hℬ₂_card, hD₂_quot, hD₂card, hD₂freq, hD₂recon, _⟩ :=
    quotient_of_fixed_trace hnorm hH₂ h2P hr₂ hs2E hfreq2
  have hEne : E.Nonempty := by
    have hneP : P ≠ U := fun e => hnorm.noTop (e ▸ hP)
    exact sdiff_nonempty.2 (fun hsub => hneP (Subset.antisymm (hnorm.subset P hP) hsub))
  have hℬ₁ne : ℬ₁.Nonempty := by
    by_contra h0; rw [not_nonempty_iff_eq_empty.1 h0, biUnion_empty] at hℬ₁_biU
    exact hEne.ne_empty hℬ₁_biU.symm
  have hℬ₂ne : ℬ₂.Nonempty := by
    by_contra h0; rw [not_nonempty_iff_eq_empty.1 h0, biUnion_empty] at hℬ₂_biU
    exact hEne.ne_empty hℬ₂_biU.symm
  -- Cubic bound on `A₂`: `a₂ > 9 n`.
  have hℬ₂_le_s : ℬ₂.card ≤ s := hℬ₂_card
  have ha2_gt9 : (9 : ℝ) * (U.card : ℝ) < (A₂.card : ℝ) := by
    have hcub := hD₂_quot.cubic_block_frequency_bound hℬ₂ne (by dsimp only [s₂]; omega) (by dsimp only [s₂]; omega)
    rw [hD₂card] at hcub
    have hcub_r : (s₂ : ℝ) ^ 4 ≤ 8 * (A₂.card : ℝ) ^ 3 := by exact_mod_cast hcub
    have hs2_lo : (752 / 1000 : ℝ) * (U.card : ℝ) < (s₂ : ℝ) := by
      have hdiv : 752 * U.card < s₂ * 1000 := by dsimp only [s₂]; omega
      have : 752 * (U.card : ℝ) < (s₂ : ℝ) * 1000 := by exact_mod_cast hdiv
      linarith
    have hs2_p4 : ((752 / 1000 : ℝ) * (U.card : ℝ)) ^ 4 < (s₂ : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hs2_lo (by positivity) (by norm_num)
    have h8a3 : 8 * (9 * (U.card : ℝ)) ^ 3 < 8 * (A₂.card : ℝ) ^ 3 := by
      have hcoeff : 8 * (9 * (U.card : ℝ)) ^ 3 < ((752 / 1000 : ℝ) * (U.card : ℝ)) ^ 4 := by
        have hpos3 : (0 : ℝ) < (U.card : ℝ) ^ 3 := by positivity
        have hrew : ((752 / 1000 : ℝ) * (U.card : ℝ)) ^ 4 - 8 * (9 * (U.card : ℝ)) ^ 3 =
            (U.card : ℝ) ^ 3 * ((752 / 1000 : ℝ) ^ 4 * (U.card : ℝ) - 8 * 9 ^ 3) := by ring
        nlinarith only [hrew, hpos3, hn23]
      linarith
    by_contra hle
    push Not at hle
    have h3le : (A₂.card : ℝ) ^ 3 ≤ (9 * (U.card : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hle 3
    linarith
  -- Both quotients have `≥ 3` blocks.
  have hℬ₁3 : 3 ≤ ℬ₁.card := by
    have hsq := hD₁_quot.two_mul_s_le_sq_card (by dsimp only [s₁]; omega) hℬ₁ne
    by_contra hlt; have : ℬ₁.card * ℬ₁.card ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
    dsimp only [s₁] at hsq; omega
  have hℬ₂3 : 3 ≤ ℬ₂.card := by
    have hsq := hD₂_quot.two_mul_s_le_sq_card (by dsimp only [s₂]; omega) hℬ₂ne
    by_contra hlt; have : ℬ₂.card * ℬ₂.card ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
    dsimp only [s₂] at hsq; omega
  -- Extract top-3 block bounds on `D₁` and `D₂`.
  obtain ⟨B₁, C₁, f₂, hB₁ℬ, hC₁ℬ, hmax1, hsec1, hpair1, hbonf1⟩ := quotient_top_three_blocks hD₁_quot hℬ₁3
  obtain ⟨B₂, C₂, h₂, hB₂ℬ, hC₂ℬ, hmax2, hsec2, hpair2, hbonf2⟩ := quotient_top_three_blocks hD₂_quot hℬ₂3
  set Δ : ℝ := (t : ℝ) - (r : ℝ)
  have hΔ_lo : (8645 / 1000 : ℝ) * (U.card : ℝ) < Δ := by linarith only [ha2_gt9, ha2_up]
  -- Helper: for any `y ∈ E`, `freq_A1(y) + freq_A2(y) ≥ Δ - s`.
  have hsum_y : ∀ y ∈ E, Δ - (s : ℝ) ≤
      ((A₁.filter (y ∈ ·)).card : ℝ) + ((A₂.filter (y ∈ ·)).card : ℝ) := by
    intro y hyE
    have htot := coplanar_ext_total_freq hnorm ht_freq hP hrP ⟨H₁, h1ℒ⟩ hℒ_sub hyE
    rw [sum_pair hne] at htot
    have heq1 : G.filter (fun X => X ∩ P = H₁ ∧ y ∈ X) = A₁.filter (y ∈ ·) := by
      ext X; simp only [A₁, mem_filter, and_assoc]
    have heq2 : G.filter (fun X => X ∩ P = H₂ ∧ y ∈ X) = A₂.filter (y ∈ ·) := by
      ext X; simp only [A₂, mem_filter, and_assoc]
    rw [heq1, heq2] at htot
    have hr_tot : (t : ℝ) ≤ (s : ℝ) + (r : ℝ) + ((A₁.filter (y ∈ ·)).card : ℝ) + ((A₂.filter (y ∈ ·)).card : ℝ) := by
      have : (t : ℝ) ≤ ((s + r + ((A₁.filter (y ∈ ·)).card + (A₂.filter (y ∈ ·)).card) : ℕ) : ℝ) := by
        exact_mod_cast htot
      push_cast at this; linarith
    linarith
  have hℬ₁s : (ℬ₁.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hℬ₁_card
  have hℬ₂s : (ℬ₂.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hℬ₂_card
  -- Lower bound `h₁ = pointOccurs D₂ B₂` using a point `y₁ ∈ C₁`.
  have hh1_lo : (2 / 3 : ℝ) * Δ - (16 / 1000 : ℝ) * (U.card : ℝ) / 3 - 2 * (s : ℝ) ≤ (pointOccurs D₂ B₂ : ℝ) := by
    obtain ⟨y₁, hy₁C₁⟩ := (hℬ₁_props C₁ hC₁ℬ).1
    have hy₁E : y₁ ∈ E := (hℬ₁_props C₁ hC₁ℬ).2.1 hy₁C₁
    have hy₁A1 : (A₁.filter (y₁ ∈ ·)).card = pointOccurs D₁ C₁ := (hD₁freq C₁ hC₁ℬ y₁ hy₁C₁).symm
    rcases mem_biUnion.1 (hℬ₂_biU.symm ▸ hE_def ▸ hy₁E) with ⟨β₂, hβ₂ℬ, hy₁β₂⟩
    have hy₁A2 : (A₂.filter (y₁ ∈ ·)).card ≤ pointOccurs D₂ B₂ := by
      rw [← hD₂freq β₂ hβ₂ℬ y₁ hy₁β₂]; exact hmax2 β₂ hβ₂ℬ
    have h1 := hsum_y y₁ hy₁E
    have hbonf1_r : 3 * (pointOccurs D₁ C₁ : ℝ) ≤ (A₁.card : ℝ) + 3 * (ℬ₁.card : ℝ) := by
      rw [hD₁card] at hbonf1; exact_mod_cast hbonf1
    have hy1_r : ((A₁.filter (y₁ ∈ ·)).card : ℝ) = (pointOccurs D₁ C₁ : ℝ) := by exact_mod_cast hy₁A1
    have hy2_r : ((A₂.filter (y₁ ∈ ·)).card : ℝ) ≤ (pointOccurs D₂ B₂ : ℝ) := by exact_mod_cast hy₁A2
    linarith only [h1, hbonf1_r, hy1_r, hy2_r, ha1_up, hℬ₁s]
  -- Lower bound `f₁ = pointOccurs D₁ B₁` using a point `y₂ ∈ C₂`.
  have hf1_lo : (2 / 3 : ℝ) * Δ - (355 / 1000 : ℝ) * (U.card : ℝ) / 3 - 2 * (s : ℝ) ≤ (pointOccurs D₁ B₁ : ℝ) := by
    obtain ⟨y₂, hy₂C₂⟩ := (hℬ₂_props C₂ hC₂ℬ).1
    have hy₂E : y₂ ∈ E := (hℬ₂_props C₂ hC₂ℬ).2.1 hy₂C₂
    have hy₂A2 : (A₂.filter (y₂ ∈ ·)).card = pointOccurs D₂ C₂ := (hD₂freq C₂ hC₂ℬ y₂ hy₂C₂).symm
    rcases mem_biUnion.1 (hℬ₁_biU.symm ▸ hE_def ▸ hy₂E) with ⟨β₁, hβ₁ℬ, hy₂β₁⟩
    have hy₂A1 : (A₁.filter (y₂ ∈ ·)).card ≤ pointOccurs D₁ B₁ := by
      rw [← hD₁freq β₁ hβ₁ℬ y₂ hy₂β₁]; exact hmax1 β₁ hβ₁ℬ
    have h1 := hsum_y y₂ hy₂E
    have hbonf2_r : 3 * (pointOccurs D₂ C₂ : ℝ) ≤ (A₂.card : ℝ) + 3 * (ℬ₂.card : ℝ) := by
      rw [hD₂card] at hbonf2; exact_mod_cast hbonf2
    have hy2_r : ((A₂.filter (y₂ ∈ ·)).card : ℝ) = (pointOccurs D₂ C₂ : ℝ) := by exact_mod_cast hy₂A2
    have hy1_r : ((A₁.filter (y₂ ∈ ·)).card : ℝ) ≤ (pointOccurs D₁ B₁ : ℝ) := by exact_mod_cast hy₂A1
    linarith only [h1, hbonf2_r, hy2_r, hy1_r, ha2_up, hℬ₂s]
  -- Either `E ⊆ B₁ ∪ B₂` (killed by `coplanar_cover_product_injection`), or some `y ∈ E \ (B₁ ∪ B₂)`
  -- (killed by asymmetric two-top bound `Δ ≤ 4(M₁ + M₂) + 21 s`)!
  by_cases hcov : E ⊆ B₁ ∪ B₂
  · have hB1_eq : (A₁.filter (B₁ ⊆ ·)).card = pointOccurs D₁ B₁ := by
      obtain ⟨y, hyB⟩ := (hℬ₁_props B₁ hB₁ℬ).1
      rw [hD₁freq B₁ hB₁ℬ y hyB]
      refine congrArg card (by
        ext X
        constructor
        · intro h; obtain ⟨hX, hB⟩ := mem_filter.1 h; exact mem_filter.2 ⟨hX, hB hyB⟩
        · intro h; obtain ⟨hX, hyX⟩ := mem_filter.1 h; refine mem_filter.2 ⟨hX, ?_⟩
          obtain ⟨Y, hYD, hXeq⟩ := hD₁recon X hX
          have hyH : y ∉ H₁ := fun h => (mem_sdiff.1 ((hℬ₁_props B₁ hB₁ℬ).2.1 hyB)).2 (h1P h)
          rw [hXeq] at hyX ⊢
          rcases mem_union.1 hyX with h | h
          · exact False.elim (hyH h)
          · rcases mem_biUnion.1 h with ⟨β, hβY, hyβ⟩
            have hEq : β = B₁ := by
              by_contra hneB
              exact disjoint_left.1 (hℬ₁_disj (mem_coe.2 (hD₁_quot.subset Y hYD hβY)) (mem_coe.2 hB₁ℬ) hneB) hyβ hyB
            exact (subset_biUnion_of_mem id (hEq ▸ hβY)).trans subset_union_right)
    have hB2_eq : (A₂.filter (B₂ ⊆ ·)).card = pointOccurs D₂ B₂ := by
      obtain ⟨y, hyB⟩ := (hℬ₂_props B₂ hB₂ℬ).1
      rw [hD₂freq B₂ hB₂ℬ y hyB]
      refine congrArg card (by
        ext X
        constructor
        · intro h; obtain ⟨hX, hB⟩ := mem_filter.1 h; exact mem_filter.2 ⟨hX, hB hyB⟩
        · intro h; obtain ⟨hX, hyX⟩ := mem_filter.1 h; refine mem_filter.2 ⟨hX, ?_⟩
          obtain ⟨Y, hYD, hXeq⟩ := hD₂recon X hX
          have hyH : y ∉ H₂ := fun h => (mem_sdiff.1 ((hℬ₂_props B₂ hB₂ℬ).2.1 hyB)).2 (h2P h)
          rw [hXeq] at hyX ⊢
          rcases mem_union.1 hyX with h | h
          · exact False.elim (hyH h)
          · rcases mem_biUnion.1 h with ⟨β, hβY, hyβ⟩
            have hEq : β = B₂ := by
              by_contra hneB
              exact disjoint_left.1 (hℬ₂_disj (mem_coe.2 (hD₂_quot.subset Y hYD hβY)) (mem_coe.2 hB₂ℬ) hneB) hyβ hyB
            exact (subset_biUnion_of_mem id (hEq ▸ hβY)).trans subset_union_right)
    have hinj := coplanar_cover_product_injection hnorm.subset
      (fun X₁ hX₁ X₂ hX₂ => coplanar_inter_mem_R hnorm hℒ_sub h1ℒ h2ℒ hne hX₁ hX₂) hcov
    dsimp only at hinj
    rw [← hA₁_def, ← hA₂_def, hB1_eq, hB2_eq, ← hR_def, ← hr_def] at hinj
    have hinj_r : (pointOccurs D₁ B₁ : ℝ) * (pointOccurs D₂ B₂ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hinj
    have hf1_5 : (5 : ℝ) * (U.card : ℝ) < (pointOccurs D₁ B₁ : ℝ) := by
      linarith only [hf1_lo, hΔ_lo, hsr]
    have hh1_5 : (5 : ℝ) * (U.card : ℝ) < (pointOccurs D₂ B₂ : ℝ) := by
      linarith only [hh1_lo, hΔ_lo, hsr]
    have hprod25 : (25 : ℝ) * (U.card : ℝ) ^ 2 < (pointOccurs D₁ B₁ : ℝ) * (pointOccurs D₂ B₂ : ℝ) := by
      nlinarith only [hf1_5, hh1_5, hn23]
    nlinarith only [hprod25, hinj_r, hr_r, hn23]
  · obtain ⟨y, hyE, hynot⟩ := not_subset.1 hcov
    have hyB1 : y ∉ B₁ := fun h => hynot (mem_union_left _ h)
    have hyB2 : y ∉ B₂ := fun h => hynot (mem_union_right _ h)
    rcases mem_biUnion.1 (hℬ₁_biU.symm ▸ hE_def ▸ hyE) with ⟨β₁, hβ₁ℬ, hyβ₁⟩
    rcases mem_biUnion.1 (hℬ₂_biU.symm ▸ hE_def ▸ hyE) with ⟨β₂, hβ₂ℬ, hyβ₂⟩
    have hneβ1 : β₁ ≠ B₁ := fun e => hyB1 (e ▸ hyβ₁)
    have hneβ2 : β₂ ≠ B₂ := fun e => hyB2 (e ▸ hyβ₂)
    have hy1_le : (A₁.filter (y ∈ ·)).card ≤ f₂ := by
      rw [← hD₁freq β₁ hβ₁ℬ y hyβ₁]; exact hsec1 β₁ hβ₁ℬ hneβ1
    have hy2_le : (A₂.filter (y ∈ ·)).card ≤ h₂ := by
      rw [← hD₂freq β₂ hβ₂ℬ y hyβ₂]; exact hsec2 β₂ hβ₂ℬ hneβ2
    have hy1_r : ((A₁.filter (y ∈ ·)).card : ℝ) ≤ (f₂ : ℝ) := by exact_mod_cast hy1_le
    have hy2_r : ((A₂.filter (y ∈ ·)).card : ℝ) ≤ (h₂ : ℝ) := by exact_mod_cast hy2_le
    have hpair1_r : (pointOccurs D₁ B₁ : ℝ) + (f₂ : ℝ) ≤ (A₁.card : ℝ) + (ℬ₁.card : ℝ) := by
      rw [hD₁card] at hpair1; exact_mod_cast hpair1
    have hpair2_r : (pointOccurs D₂ B₂ : ℝ) + (h₂ : ℝ) ≤ (A₂.card : ℝ) + (ℬ₂.card : ℝ) := by
      rw [hD₂card] at hpair2; exact_mod_cast hpair2
    have hsy := hsum_y y hyE
    linarith only [hsy, hy1_r, hy2_r, hpair1_r, hpair2_r, hf1_lo, hh1_lo, ha1_up, ha2_up, hℬ₁s, hℬ₂s,
      hΔ_lo, hsr]

/-- Symmetric wrapper: excludes any two distinct coplanar rank-2 lines `H₁, H₂ ⊆ P` with both
`< 0.865 n` and union `> 0.8841 n` (handles both Case 3.3 and Case 3.5). -/
theorem two_coplanar_excluded_8841
    {G : Finset (Finset ℕ)} {U P H₁ H₂ : Finset ℕ} {t : ℕ}
    (hnorm : Normalized G U (chainRank G))
    (hGcard : G.card = 2 * t)
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hn : 23000 ≤ U.card)
    (hP : P ∈ G) (hrP : chainRank G P = 3)
    (hH₁ : H₁ ∈ G) (hr₁ : chainRank G H₁ = 2) (h1P : H₁ ⊆ P) (hs₁ : ∀ x ∈ H₁, {x} ∈ G)
    (hlt1 : 1000 * H₁.card < 865 * U.card)
    (hH₂ : H₂ ∈ G) (hr₂ : chainRank G H₂ = 2) (h2P : H₂ ⊆ P) (hs₂ : ∀ x ∈ H₂, {x} ∈ G)
    (hlt2 : 1000 * H₂.card < 865 * U.card)
    (hne : H₁ ≠ H₂)
    (hu8841 : 8841 * U.card < 10000 * (H₁ ∪ H₂).card) :
    False := by
  rcases le_total H₁.card H₂.card with hle | hle
  · exact two_coplanar_excluded_ordered hnorm hGcard ht_freq hn hP hrP
      hH₁ hr₁ h1P hs₁ hH₂ hr₂ h2P hs₂ hne hle hlt2 hu8841
  · exact two_coplanar_excluded_ordered hnorm hGcard ht_freq hn hP hrP
      hH₂ hr₂ h2P hs₂ hH₁ hr₁ h1P hs₁ hne.symm hle hlt1 (by rw [union_comm]; exact hu8841)

/-! ## Case 3.4: three coplanar lines all `≥ 0.01 n` -/

theorem three_coplanar_all_large_excluded
    {G : Finset (Finset ℕ)} {U P H₁ H₂ H₃ : Finset ℕ} {t : ℕ}
    (hnorm : Normalized G U (chainRank G))
    (hGcard : G.card = 2 * t)
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hn : 23000 ≤ U.card)
    (ht19 : 19 * U.card < t)
    (hP : P ∈ G) (hrP : chainRank G P = 3)
    (hcap69 : (occurs G P : ℝ) < (69 / 100 : ℝ) * (t : ℝ))
    (hH₁ : H₁ ∈ G) (hr₁ : chainRank G H₁ = 2) (h1P : H₁ ⊆ P) (hs₁ : ∀ x ∈ H₁, {x} ∈ G) (hk1 : U.card ≤ 100 * H₁.card)
    (hH₂ : H₂ ∈ G) (hr₂ : chainRank G H₂ = 2) (h2P : H₂ ⊆ P) (hs₂ : ∀ x ∈ H₂, {x} ∈ G) (hk2 : U.card ≤ 100 * H₂.card)
    (hH₃ : H₃ ∈ G) (hr₃ : chainRank G H₃ = 2) (h3P : H₃ ⊆ P) (hs₃ : ∀ x ∈ H₃, {x} ∈ G) (hk3 : U.card ≤ 100 * H₃.card)
    (hne12 : H₁ ≠ H₂) (hne13 : H₁ ≠ H₃) (hne23 : H₂ ≠ H₃)
    (hd : (U \ (H₁ ∪ H₂ ∪ H₃)).card ≤ 2434) :
    False := by
  classical
  let ℒ : Finset (Finset ℕ) := {H₁, H₂, H₃}
  have hℒ_props : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P ∧ ∀ x ∈ H, {x} ∈ G := by
    intro H hH; simp only [ℒ, mem_insert, mem_singleton] at hH
    rcases hH with rfl | rfl | rfl
    · exact ⟨hH₁, hr₁, h1P, hs₁⟩
    · exact ⟨hH₂, hr₂, h2P, hs₂⟩
    · exact ⟨hH₃, hr₃, h3P, hs₃⟩
  have hℒ_sub : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P :=
    fun H hH => ⟨(hℒ_props H hH).1, (hℒ_props H hH).2.1, (hℒ_props H hH).2.2.1⟩
  have h1ℒ : H₁ ∈ ℒ := by simp [ℒ]
  have h2ℒ : H₂ ∈ ℒ := by simp [ℒ]
  have h3ℒ : H₃ ∈ ℒ := by simp [ℒ]
  have hℒcard : ℒ.card = 3 := by
    simp only [ℒ]; rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
  have hUL : ℒ.biUnion id = H₁ ∪ H₂ ∪ H₃ := by simp [ℒ, union_assoc]
  set E := U \ P with hE_def
  set s := E.card with hs_def
  set p := occurs G P with hp_def
  set R := G.filter (fun X => ∀ H ∈ ℒ, ¬ H ⊆ X) with hR_def
  set r := R.card with hr_def
  have hsum3 : ∀ (g : Finset ℕ → ℕ), ∑ H ∈ ℒ, g H = g H₁ + g H₂ + g H₃ := fun g => by
    simp only [ℒ]
    rw [sum_insert (by simp [hne12, hne13]), sum_pair hne23, add_assoc]
  -- Partition `p + r + a₁ + a₂ + a₃ = 2 * t`.
  have hpart : p + r + ((G.filter (fun X => X ∩ P = H₁)).card +
      (G.filter (fun X => X ∩ P = H₂)).card + (G.filter (fun X => X ∩ P = H₃)).card) = 2 * t := by
    have hp := coplanar_partition hnorm hGcard hP hrP ⟨H₁, h1ℒ⟩ hℒ_sub
    rw [hsum3] at hp; exact hp
  -- `s ≤ 2434`, `10000 * s < 1059 * n`, `10000 * u > 8941 * n`.
  have hs_le : s ≤ 2434 :=
    (card_le_card (sdiff_subset_sdiff Subset.rfl (union_subset (union_subset h1P h2P) h3P))).trans hd
  have hu_eq : (U \ (H₁ ∪ H₂ ∪ H₃)).card + (H₁ ∪ H₂ ∪ H₃).card = U.card :=
    card_sdiff_add_card_eq_card (union_subset (union_subset (hnorm.subset H₁ hH₁) (hnorm.subset H₂ hH₂)) (hnorm.subset H₃ hH₃))
  have hs_frac : 10000 * s < 1059 * U.card := by omega
  have hu_lo : 8941 * U.card < 10000 * (H₁ ∪ H₂ ∪ H₃).card := by omega
  -- Exclusive side bounds `e_i > 0.00991 n`.
  have he_lo : ∀ H ∈ ℒ, 991 * U.card < 100000 * (H \ (ℒ.erase H).biUnion id).card := by
    intro H hHℒ
    have hge := coplanar_excl_card hnorm hℒ_props hHℒ
    rw [hℒcard] at hge
    simp only [ℒ, mem_insert, mem_singleton] at hHℒ
    rcases hHℒ with rfl | rfl | rfl <;> omega
  -- Upper bound on `p ≤ B(s)` and `r < 0.00566 n^2`.
  have hp_B : p ≤ 1 + s + s.choose 2 :=
    card_fiber_le_B_of_rank_three hnorm.closed hnorm.subset hnorm.mono hnorm.top hP (by omega)
  have h2p : 2 * p ≤ s * s + s + 2 := by
    have h2 := two_mul_choose_two s
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · simp [h0] at hp_B ⊢; omega
    · zify [hpos] at h2 hp_B ⊢; nlinarith only [h2, hp_B]
  have hn23 : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
  have hsr : (s : ℝ) < (1059 / 10000 : ℝ) * (U.card : ℝ) := by
    have : 10000 * (s : ℝ) < 1059 * (U.card : ℝ) := by exact_mod_cast hs_frac
    linarith
  have hur : (8941 / 10000 : ℝ) * (U.card : ℝ) < ((H₁ ∪ H₂ ∪ H₃).card : ℝ) := by
    have : 8941 * (U.card : ℝ) < 10000 * ((H₁ ∪ H₂ ∪ H₃).card : ℝ) := by exact_mod_cast hu_lo
    linarith
  have hp_r : (p : ℝ) < (561 / 100000 : ℝ) * (U.card : ℝ) ^ 2 := by
    have h2pr : 2 * (p : ℝ) ≤ (s : ℝ) ^ 2 + (s : ℝ) + 2 := by
      have : ((2 * p : ℕ) : ℝ) ≤ ((s * s + s + 2 : ℕ) : ℝ) := by exact_mod_cast h2p
      push_cast at this; nlinarith only [this]
    have hsnn : (0 : ℝ) ≤ (s : ℝ) := by positivity
    have hs2 : (s : ℝ) ^ 2 < (1059 / 10000 : ℝ) ^ 2 * (U.card : ℝ) ^ 2 := by
      nlinarith only [hsr, hsnn, hn23]
    nlinarith only [h2pr, hs2, hsr, hn23]
  -- Exclusive side inequalities in `ℝ`.
  let ex (H : Finset ℕ) : ℝ := ((H \ (ℒ.erase H).biUnion id).card : ℝ)
  have hex_lo : ∀ H ∈ ℒ, (991 / 100000 : ℝ) * (U.card : ℝ) < ex H := fun H hH => by
    have : 991 * (U.card : ℝ) < 100000 * ex H := by dsimp only [ex]; exact_mod_cast he_lo H hH
    linarith
  have hex_pos : ∀ H ∈ ℒ, 0 < ex H := fun H hH => by linarith [hex_lo H hH]
  have hside_r : ∀ H ∈ ℒ, (t : ℝ) ≤ (p : ℝ) + ((G.filter (fun X => X ∩ P = H)).card : ℝ) + (r : ℝ) / ex H := by
    intro H hH
    have hnat := coplanar_excl_freq hnorm ht_freq hP hrP hℒ_props hH
    dsimp only at hnat
    have hr' : ex H * (t : ℝ) ≤ ex H * (p : ℝ) + ex H * ((G.filter (fun X => X ∩ P = H)).card : ℝ) + (r : ℝ) := by
      dsimp only [ex]; exact_mod_cast hnat
    have hpos := hex_pos H hH
    have hmul : ex H * ((r : ℝ) / ex H) = (r : ℝ) := mul_div_cancel₀ _ (ne_of_gt hpos)
    nlinarith only [hr', hmul, hpos]
  have hpart_r : (p : ℝ) + (r : ℝ) + ((G.filter (fun X => X ∩ P = H₁)).card : ℝ) +
      ((G.filter (fun X => X ∩ P = H₂)).card : ℝ) + ((G.filter (fun X => X ∩ P = H₃)).card : ℝ) = 2 * (t : ℝ) := by
    have : ((p + r + ((G.filter (fun X => X ∩ P = H₁)).card + (G.filter (fun X => X ∩ P = H₂)).card +
        (G.filter (fun X => X ∩ P = H₃)).card) : ℕ) : ℝ) = ((2 * t : ℕ) : ℝ) := by exact_mod_cast hpart
    push_cast at this; linarith
  set eps : ℝ := 1 / ex H₁ + 1 / ex H₂ + 1 / ex H₃
  have hsum_ineq : (t : ℝ) + (1 - eps) * (r : ℝ) ≤ 2 * (p : ℝ) := by
    have s1 := hside_r H₁ h1ℒ
    have s2 := hside_r H₂ h2ℒ
    have s3 := hside_r H₃ h3ℒ
    have hrew : (r : ℝ) / ex H₁ + (r : ℝ) / ex H₂ + (r : ℝ) / ex H₃ = eps * (r : ℝ) := by
      simp only [eps]; ring
    linarith
  have heps_lt : eps < (132 / 10000 : ℝ) := by
    have i1 : 1 / ex H₁ < 1 / ((991 / 100000 : ℝ) * 23000) := one_div_lt_one_div_of_lt (by norm_num) (by linarith [hex_lo H₁ h1ℒ])
    have i2 : 1 / ex H₂ < 1 / ((991 / 100000 : ℝ) * 23000) := one_div_lt_one_div_of_lt (by norm_num) (by linarith [hex_lo H₂ h2ℒ])
    have i3 : 1 / ex H₃ < 1 / ((991 / 100000 : ℝ) * 23000) := one_div_lt_one_div_of_lt (by norm_num) (by linarith [hex_lo H₃ h3ℒ])
    linarith
  have hpr_le2t : (p : ℝ) + (r : ℝ) ≤ 2 * (t : ℝ) := by
    have : p + r ≤ 2 * t := by omega
    exact_mod_cast this
  have hr_r : (r : ℝ) < (566 / 100000 : ℝ) * (U.card : ℝ) ^ 2 := by
    have hrnn : (0 : ℝ) ≤ (r : ℝ) := by positivity
    have h1 : (3 - 2 * eps) * (r : ℝ) ≤ 3 * (p : ℝ) := by linarith
    have h2 : (29736 / 10000 : ℝ) * (r : ℝ) ≤ 3 * (p : ℝ) := by nlinarith only [h1, heps_lt, hrnn]
    nlinarith only [h2, hp_r]
  have hMi_lt : ∀ H ∈ ℒ, (r : ℝ) / ex H < (572 / 1000 : ℝ) * (U.card : ℝ) := fun H hH => by
    rw [div_lt_iff₀ (hex_pos H hH)]
    nlinarith only [hr_r, hex_lo H hH, hn23]
  -- Exterior frequency `≥ s_min := 216 * U.card / 1000 + 1 > s`, so every `H ∈ ℒ` has a top block!
  let s_min : ℕ := 216 * U.card / 1000 + 1
  have hs_minE : s < s_min := by dsimp only [s_min]; omega
  have hfreq_all : ∀ H ∈ ℒ, ∀ y ∈ E, s_min ≤ (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card := by
    intro H hH y hyE
    have hcr := coplanar_cross_ext_freq hnorm hP hrP hℒ_props hH hyE
    dsimp only at hcr
    rw [hUL] at hcr
    have hcr_r : ex H * ((H₁ ∪ H₂ ∪ H₃).card : ℝ) ≤
        ex H * (s : ℝ) + ex H * ((G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card : ℝ) + (r : ℝ) := by
      dsimp only [ex]; exact_mod_cast hcr
    have hpos := hex_pos H hH
    have hmul : ex H * ((r : ℝ) / ex H) = (r : ℝ) := mul_div_cancel₀ _ (ne_of_gt hpos)
    have hfy_r : (2162 / 10000 : ℝ) * (U.card : ℝ) < ((G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card : ℝ) := by
      nlinarith only [hcr_r, hmul, hpos, hur, hsr, hMi_lt H hH]
    have hsmin_r : (s_min : ℝ) ≤ (216 / 1000 : ℝ) * (U.card : ℝ) + 1 := by
      have hdiv : (216 * U.card / 1000) * 1000 ≤ 216 * U.card := Nat.div_mul_le_self _ _
      have hr' : (((216 * U.card / 1000) * 1000 : ℕ) : ℝ) ≤ ((216 * U.card : ℕ) : ℝ) := by exact_mod_cast hdiv
      push_cast at hr'
      have : (s_min : ℝ) = ((216 * U.card / 1000 : ℕ) : ℝ) + 1 := by simp [s_min]
      linarith
    have hlt : (s_min : ℝ) < ((G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hlt)
  obtain ⟨T₁, _, _, hf1_ge, hf1_max, hf1_off⟩ := quotient_top_block_summary hnorm hP hH₁ h1P hr₁ hs_minE (hfreq_all H₁ h1ℒ)
  obtain ⟨T₂, _, _, hf2_ge, hf2_max, hf2_off⟩ := quotient_top_block_summary hnorm hP hH₂ h2P hr₂ hs_minE (hfreq_all H₂ h2ℒ)
  obtain ⟨T₃, _, _, hf3_ge, hf3_max, hf3_off⟩ := quotient_top_block_summary hnorm hP hH₃ h3P hr₃ hs_minE (hfreq_all H₃ h3ℒ)
  set f₁ := ((G.filter (fun X => X ∩ P = H₁)).filter (T₁ ⊆ ·)).card
  set f₂ := ((G.filter (fun X => X ∩ P = H₂)).filter (T₂ ⊆ ·)).card
  set f₃ := ((G.filter (fun X => X ∩ P = H₃)).filter (T₃ ⊆ ·)).card
  -- No pair `T_i ∪ T_j` covers `E` (cover-product `s_min^2 > 0.0466 n^2 > 0.00566 n^2 > r`).
  have hsmin_sq_gt_r : r < s_min * s_min := by
    have hdiv : 216 * U.card < s_min * 1000 := by dsimp only [s_min]; omega
    have hsmin_lo : (216 / 1000 : ℝ) * (U.card : ℝ) < (s_min : ℝ) := by
      have : 216 * (U.card : ℝ) < (s_min : ℝ) * 1000 := by exact_mod_cast hdiv
      linarith
    have hsq : (r : ℝ) < (s_min : ℝ) * (s_min : ℝ) := by nlinarith only [hsmin_lo, hr_r, hn23]
    exact_mod_cast hsq
  have hno_cov : ∀ {Ha Hb Ta Tb : Finset ℕ}, Ha ∈ ℒ → Hb ∈ ℒ → Ha ≠ Hb →
      s_min ≤ ((G.filter (fun X => X ∩ P = Ha)).filter (Ta ⊆ ·)).card →
      s_min ≤ ((G.filter (fun X => X ∩ P = Hb)).filter (Tb ⊆ ·)).card →
      ¬ E ⊆ Ta ∪ Tb := by
    intro Ha Hb Ta Tb haℒ hbℒ hneab hfa hfb hcov
    have hinj := coplanar_cover_product_injection hnorm.subset
      (fun X₁ hX₁ X₂ hX₂ => coplanar_inter_mem_R hnorm hℒ_sub haℒ hbℒ hneab hX₁ hX₂) hcov
    dsimp only at hinj
    have hprod : s_min * s_min ≤ r := (Nat.mul_le_mul hfa hfb).trans hinj
    omega
  -- Off-cover pair inequality: `f_a + f_b ≤ t - p + 3 s` for every pair!
  have hpair_ineq : ∀ {Ha Hb Hc Ta Tb : Finset ℕ},
      Ha ∈ ℒ → Hb ∈ ℒ → Ha ≠ Hb →
      (G.filter (fun X => X ∩ P = H₁)).card + (G.filter (fun X => X ∩ P = H₂)).card +
        (G.filter (fun X => X ∩ P = H₃)).card =
      (G.filter (fun X => X ∩ P = Ha)).card + (G.filter (fun X => X ∩ P = Hb)).card +
        (G.filter (fun X => X ∩ P = Hc)).card →
      (∀ y ∈ E, t ≤ s + r + ((G.filter (fun X => X ∩ P = Ha ∧ y ∈ X)).card +
        (G.filter (fun X => X ∩ P = Hb ∧ y ∈ X)).card + (G.filter (fun X => X ∩ P = Hc ∧ y ∈ X)).card)) →
      s_min ≤ ((G.filter (fun X => X ∩ P = Ha)).filter (Ta ⊆ ·)).card →
      s_min ≤ ((G.filter (fun X => X ∩ P = Hb)).filter (Tb ⊆ ·)).card →
      (∀ y ∈ E \ Ta, (G.filter (fun X => X ∩ P = Ha ∧ y ∈ X)).card +
        ((G.filter (fun X => X ∩ P = Ha)).filter (Ta ⊆ ·)).card ≤ (G.filter (fun X => X ∩ P = Ha)).card + s) →
      (∀ y ∈ E \ Tb, (G.filter (fun X => X ∩ P = Hb ∧ y ∈ X)).card +
        ((G.filter (fun X => X ∩ P = Hb)).filter (Tb ⊆ ·)).card ≤ (G.filter (fun X => X ∩ P = Hb)).card + s) →
      ((G.filter (fun X => X ∩ P = Ha)).filter (Ta ⊆ ·)).card +
        ((G.filter (fun X => X ∩ P = Hb)).filter (Tb ⊆ ·)).card + p ≤ t + 3 * s := by
    intro Ha Hb Hc Ta Tb haℒ hbℒ hneab hsum_a htot_y hfa hfb hoffa hoffb
    obtain ⟨y, hyE, hynot⟩ := not_subset.1 (hno_cov haℒ hbℒ hneab hfa hfb)
    have hya := hoffa y (mem_sdiff.2 ⟨hyE, fun h => hynot (mem_union_left _ h)⟩)
    have hyb := hoffb y (mem_sdiff.2 ⟨hyE, fun h => hynot (mem_union_right _ h)⟩)
    have hyc : (G.filter (fun X => X ∩ P = Hc ∧ y ∈ X)).card ≤ (G.filter (fun X => X ∩ P = Hc)).card :=
      card_le_card fun X hX => mem_filter.2 ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2.1⟩
    have hty := htot_y y hyE
    omega
  have htot_all : ∀ y ∈ E, t ≤ s + r + ((G.filter (fun X => X ∩ P = H₁ ∧ y ∈ X)).card +
      (G.filter (fun X => X ∩ P = H₂ ∧ y ∈ X)).card + (G.filter (fun X => X ∩ P = H₃ ∧ y ∈ X)).card) := by
    intro y hyE
    have h := coplanar_ext_total_freq hnorm ht_freq hP hrP ⟨H₁, h1ℒ⟩ hℒ_sub hyE
    rw [hsum3] at h; exact h
  have hp12 : f₁ + f₂ + p ≤ t + 3 * s := hpair_ineq (Hc := H₃) h1ℒ h2ℒ hne12 rfl htot_all hf1_ge hf2_ge hf1_off hf2_off
  have hp13 : f₁ + f₃ + p ≤ t + 3 * s := hpair_ineq (Hc := H₂) h1ℒ h3ℒ hne13 (by omega)
    (fun y hy => by have := htot_all y hy; omega) hf1_ge hf3_ge hf1_off hf3_off
  have hp23 : f₂ + f₃ + p ≤ t + 3 * s := hpair_ineq (Hc := H₁) h2ℒ h3ℒ hne23 (by omega)
    (fun y hy => by have := htot_all y hy; omega) hf2_ge hf3_ge hf2_off hf3_off
  -- Lower bound `f₁ + f₂ + f₃ ≥ t - r - s` by picking any `y ∈ E`.
  have hEne : E.Nonempty := by
    have hneP : P ≠ U := fun e => hnorm.noTop (e ▸ hP)
    exact sdiff_nonempty.2 (fun hsub => hneP (Subset.antisymm (hnorm.subset P hP) hsub))
  obtain ⟨y₀, hy₀E⟩ := hEne
  have hf_sum_lo : t ≤ s + r + (f₁ + f₂ + f₃) := by
    have h1 := htot_all y₀ hy₀E
    have m1 := hf1_max y₀ hy₀E
    have m2 := hf2_max y₀ hy₀E
    have m3 := hf3_max y₀ hy₀E
    omega
  -- Combine in `ℝ`: `t - p ≤ 2 * eps * r + 11 * s < 4.6 n` vs `t - p > 0.31 * 19 n = 5.89 n`!
  have h1_r : 2 * ((f₁ : ℝ) + (f₂ : ℝ) + (f₃ : ℝ)) + 3 * (p : ℝ) ≤ 3 * (t : ℝ) + 9 * (s : ℝ) := by
    have : 2 * (f₁ + f₂ + f₃) + 3 * p ≤ 3 * t + 9 * s := by omega
    exact_mod_cast this
  have h2_r : (t : ℝ) ≤ (s : ℝ) + (r : ℝ) + ((f₁ : ℝ) + (f₂ : ℝ) + (f₃ : ℝ)) := by
    have : t ≤ s + r + (f₁ + f₂ + f₃) := hf_sum_lo
    exact_mod_cast this
  have heps_r : eps * (r : ℝ) < (1716 / 1000 : ℝ) * (U.card : ℝ) := by
    have hrew : eps * (r : ℝ) = (r : ℝ) / ex H₁ + (r : ℝ) / ex H₂ + (r : ℝ) / ex H₃ := by
      simp only [eps]; ring
    linarith [hMi_lt H₁ h1ℒ, hMi_lt H₂ h2ℒ, hMi_lt H₃ h3ℒ]
  have ht19_r : 19 * (U.card : ℝ) < (t : ℝ) := by exact_mod_cast ht19
  linarith

/-! ## Case 3.6: four coplanar lines all `≥ 71` -/

theorem four_coplanar_excluded
    {G : Finset (Finset ℕ)} {U P H₁ H₂ H₃ H₄ : Finset ℕ} {t : ℕ}
    (hnorm : Normalized G U (chainRank G))
    (hGcard : G.card = 2 * t)
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hn : 23000 ≤ U.card)
    (hP : P ∈ G) (hrP : chainRank G P = 3)
    (hcap69 : (occurs G P : ℝ) < (69 / 100 : ℝ) * (t : ℝ))
    (hH₁ : H₁ ∈ G) (hr₁ : chainRank G H₁ = 2) (h1P : H₁ ⊆ P) (hs₁ : ∀ x ∈ H₁, {x} ∈ G) (hk1 : 71 ≤ H₁.card)
    (hH₂ : H₂ ∈ G) (hr₂ : chainRank G H₂ = 2) (h2P : H₂ ⊆ P) (hs₂ : ∀ x ∈ H₂, {x} ∈ G) (hk2 : 71 ≤ H₂.card)
    (hH₃ : H₃ ∈ G) (hr₃ : chainRank G H₃ = 2) (h3P : H₃ ⊆ P) (hs₃ : ∀ x ∈ H₃, {x} ∈ G) (hk3 : 71 ≤ H₃.card)
    (hH₄ : H₄ ∈ G) (hr₄ : chainRank G H₄ = 2) (h4P : H₄ ⊆ P) (hs₄ : ∀ x ∈ H₄, {x} ∈ G) (hk4 : 71 ≤ H₄.card)
    (hne12 : H₁ ≠ H₂) (hne13 : H₁ ≠ H₃) (hne14 : H₁ ≠ H₄)
    (hne23 : H₂ ≠ H₃) (hne24 : H₂ ≠ H₄) (hne34 : H₃ ≠ H₄)
    (hd : (U \ (H₁ ∪ H₂ ∪ H₃ ∪ H₄)).card ≤ 2434) :
    False := by
  classical
  let ℒ : Finset (Finset ℕ) := {H₁, H₂, H₃, H₄}
  have hℒ_props : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P ∧ ∀ x ∈ H, {x} ∈ G := by
    intro H hH; simp only [ℒ, mem_insert, mem_singleton] at hH
    rcases hH with rfl | rfl | rfl | rfl
    · exact ⟨hH₁, hr₁, h1P, hs₁⟩
    · exact ⟨hH₂, hr₂, h2P, hs₂⟩
    · exact ⟨hH₃, hr₃, h3P, hs₃⟩
    · exact ⟨hH₄, hr₄, h4P, hs₄⟩
  have hℒ_sub : ∀ H ∈ ℒ, H ∈ G ∧ chainRank G H = 2 ∧ H ⊆ P :=
    fun H hH => ⟨(hℒ_props H hH).1, (hℒ_props H hH).2.1, (hℒ_props H hH).2.2.1⟩
  have h1ℒ : H₁ ∈ ℒ := by simp [ℒ]
  have h2ℒ : H₂ ∈ ℒ := by simp [ℒ]
  have h3ℒ : H₃ ∈ ℒ := by simp [ℒ]
  have h4ℒ : H₄ ∈ ℒ := by simp [ℒ]
  have hℒcard : ℒ.card = 4 := by
    simp only [ℒ]
    rw [card_insert_of_notMem (by simp [hne12, hne13, hne14]),
      card_insert_of_notMem (by simp [hne23, hne24]), card_pair hne34]
  have hUL : ℒ.biUnion id = H₁ ∪ H₂ ∪ H₃ ∪ H₄ := by simp [ℒ, union_assoc]
  set E := U \ P with hE_def
  set s := E.card with hs_def
  set p := occurs G P with hp_def
  set R := G.filter (fun X => ∀ H ∈ ℒ, ¬ H ⊆ X) with hR_def
  set r := R.card with hr_def
  have hsum4 : ∀ (g : Finset ℕ → ℕ), ∑ H ∈ ℒ, g H = g H₁ + g H₂ + g H₃ + g H₄ := fun g => by
    simp only [ℒ]
    rw [sum_insert (by simp [hne12, hne13, hne14]), sum_insert (by simp [hne23, hne24]),
      sum_pair hne34]; omega
  -- Partition `p + r + a₁ + a₂ + a₃ + a₄ = 2 * t`.
  have hpart : p + r + ((G.filter (fun X => X ∩ P = H₁)).card + (G.filter (fun X => X ∩ P = H₂)).card +
      (G.filter (fun X => X ∩ P = H₃)).card + (G.filter (fun X => X ∩ P = H₄)).card) = 2 * t := by
    have hp := coplanar_partition hnorm hGcard hP hrP ⟨H₁, h1ℒ⟩ hℒ_sub
    rw [hsum4] at hp; exact hp
  have hs_le : s ≤ 2434 :=
    (card_le_card (sdiff_subset_sdiff Subset.rfl (union_subset (union_subset (union_subset h1P h2P) h3P) h4P))).trans hd
  have hu_eq : (U \ (H₁ ∪ H₂ ∪ H₃ ∪ H₄)).card + (H₁ ∪ H₂ ∪ H₃ ∪ H₄).card = U.card :=
    card_sdiff_add_card_eq_card (union_subset (union_subset (union_subset (hnorm.subset H₁ hH₁)
      (hnorm.subset H₂ hH₂)) (hnorm.subset H₃ hH₃)) (hnorm.subset H₄ hH₄))
  -- Exclusive side `e_i ≥ 68`, so `68 * t ≤ 68 * p + 68 * a_i + r`!
  have he68 : ∀ H ∈ ℒ, 68 ≤ (H \ (ℒ.erase H).biUnion id).card := by
    intro H hHℒ
    have hge := coplanar_excl_card hnorm hℒ_props hHℒ
    rw [hℒcard] at hge
    simp only [ℒ, mem_insert, mem_singleton] at hHℒ
    rcases hHℒ with rfl | rfl | rfl | rfl <;> omega
  have hside68 : ∀ H ∈ ℒ, 68 * t ≤ 68 * p + 68 * (G.filter (fun X => X ∩ P = H)).card + r := by
    intro H hH
    have hex := coplanar_excl_freq hnorm ht_freq hP hrP hℒ_props hH
    dsimp only at hex
    have h68 := he68 H hH
    set e := (H \ (ℒ.erase H).biUnion id).card
    set a := (G.filter (fun X => X ∩ P = H)).card
    change e * t ≤ e * p + e * a + r at hex
    by_cases hle : t ≤ p + a
    · omega
    · have h1 : e * (t - (p + a)) ≤ r := by
        have : e * (t - (p + a)) + e * (p + a) = e * t := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        rw [Nat.mul_add] at this; omega
      have h2 : 68 * (t - (p + a)) ≤ r := (Nat.mul_le_mul_right _ h68).trans h1
      omega
  -- Sum over the 4 lines: `17 * (2 * t) + 16 * r ≤ 17 * (3 * p)` (i.e. `34 * t + 16 * r ≤ 51 * p`).
  have hsum4_ineq : 34 * t + 16 * r ≤ 51 * p := by
    have s1 := hside68 H₁ h1ℒ
    have s2 := hside68 H₂ h2ℒ
    have s3 := hside68 H₃ h3ℒ
    have s4 := hside68 H₄ h4ℒ
    omega
  -- Absolute cap on `p ≤ B(2434) = 2,963,396`, and `100 * p < 69 * t`, hence `r < 320,000`!
  have hp_cap : p ≤ 2963396 := by
    have hB : p ≤ 1 + s + s.choose 2 :=
      card_fiber_le_B_of_rank_three hnorm.closed hnorm.subset hnorm.mono hnorm.top hP (by omega)
    have hch : s.choose 2 ≤ (2434 : ℕ).choose 2 := Nat.choose_le_choose 2 hs_le
    have hval : (2434 : ℕ).choose 2 = 2960961 := by have := two_mul_choose_two 2434; omega
    omega
  have hcap69_nat : 100 * p < 69 * t := by
    have : (100 * p : ℝ) < (69 * t : ℝ) := by linarith
    exact_mod_cast this
  have hr_cap : r < 320000 := by omega
  -- Every `y ∈ E` has `A_i`-frequency `≥ 13,000 > s` (`2434`)!
  have hfreq_all : ∀ H ∈ ℒ, ∀ y ∈ E, 13000 ≤ (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card := by
    intro H hH y hyE
    have hcr := coplanar_cross_ext_freq hnorm hP hrP hℒ_props hH hyE
    dsimp only at hcr
    rw [hUL] at hcr
    have h68 := he68 H hH
    set e := (H \ (ℒ.erase H).biUnion id).card
    set fy := (G.filter (fun X => X ∩ P = H ∧ y ∈ X)).card
    change e * (H₁ ∪ H₂ ∪ H₃ ∪ H₄).card ≤ e * s + e * fy + r at hcr
    have hu_ge : 20566 ≤ (H₁ ∪ H₂ ∪ H₃ ∪ H₄).card := by omega
    by_cases hfy : 13000 ≤ fy
    · exact hfy
    · have hsub : 5132 ≤ (H₁ ∪ H₂ ∪ H₃ ∪ H₄).card - (s + fy) := by omega
      have hmul : 68 * 5132 ≤ e * ((H₁ ∪ H₂ ∪ H₃ ∪ H₄).card - (s + fy)) := Nat.mul_le_mul h68 hsub
      have h1 : e * ((H₁ ∪ H₂ ∪ H₃ ∪ H₄).card - (s + fy)) + e * (s + fy) = e * (H₁ ∪ H₂ ∪ H₃ ∪ H₄).card := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_add] at h1
      omega
  have hs_lt13k : s < 13000 := by omega
  obtain ⟨T₁, _, _, hf1_ge, hf1_max, hf1_off⟩ := quotient_top_block_summary hnorm hP hH₁ h1P hr₁ hs_lt13k (hfreq_all H₁ h1ℒ)
  obtain ⟨T₂, _, _, hf2_ge, hf2_max, hf2_off⟩ := quotient_top_block_summary hnorm hP hH₂ h2P hr₂ hs_lt13k (hfreq_all H₂ h2ℒ)
  obtain ⟨T₃, _, _, hf3_ge, hf3_max, hf3_off⟩ := quotient_top_block_summary hnorm hP hH₃ h3P hr₃ hs_lt13k (hfreq_all H₃ h3ℒ)
  obtain ⟨T₄, _, _, hf4_ge, hf4_max, hf4_off⟩ := quotient_top_block_summary hnorm hP hH₄ h4P hr₄ hs_lt13k (hfreq_all H₄ h4ℒ)
  set f₁ := ((G.filter (fun X => X ∩ P = H₁)).filter (T₁ ⊆ ·)).card
  set f₂ := ((G.filter (fun X => X ∩ P = H₂)).filter (T₂ ⊆ ·)).card
  set f₃ := ((G.filter (fun X => X ∩ P = H₃)).filter (T₃ ⊆ ·)).card
  set f₄ := ((G.filter (fun X => X ∩ P = H₄)).filter (T₄ ⊆ ·)).card
  -- No pair `T_i ∪ T_j` covers `E` (`13000 * 13000 = 169,000,000 > 320,000 > r`).
  have hno_cov : ∀ {Ha Hb Ta Tb : Finset ℕ}, Ha ∈ ℒ → Hb ∈ ℒ → Ha ≠ Hb →
      13000 ≤ ((G.filter (fun X => X ∩ P = Ha)).filter (Ta ⊆ ·)).card →
      13000 ≤ ((G.filter (fun X => X ∩ P = Hb)).filter (Tb ⊆ ·)).card →
      ¬ E ⊆ Ta ∪ Tb := by
    intro Ha Hb Ta Tb haℒ hbℒ hneab hfa hfb hcov
    have hinj := coplanar_cover_product_injection hnorm.subset
      (fun X₁ hX₁ X₂ hX₂ => coplanar_inter_mem_R hnorm hℒ_sub haℒ hbℒ hneab hX₁ hX₂) hcov
    dsimp only at hinj
    have hprod : 13000 * 13000 ≤ r := (Nat.mul_le_mul hfa hfb).trans hinj
    omega
  have htot_all : ∀ y ∈ E, t ≤ s + r + ((G.filter (fun X => X ∩ P = H₁ ∧ y ∈ X)).card +
      (G.filter (fun X => X ∩ P = H₂ ∧ y ∈ X)).card +
      (G.filter (fun X => X ∩ P = H₃ ∧ y ∈ X)).card +
      (G.filter (fun X => X ∩ P = H₄ ∧ y ∈ X)).card) := by
    intro y hyE
    have h := coplanar_ext_total_freq hnorm ht_freq hP hrP ⟨H₁, h1ℒ⟩ hℒ_sub hyE
    rw [hsum4] at h; exact h
  have hpair_ineq : ∀ {Ha Hb Hc Hd Ta Tb : Finset ℕ},
      Ha ∈ ℒ → Hb ∈ ℒ → Ha ≠ Hb →
      (G.filter (fun X => X ∩ P = H₁)).card + (G.filter (fun X => X ∩ P = H₂)).card +
        (G.filter (fun X => X ∩ P = H₃)).card + (G.filter (fun X => X ∩ P = H₄)).card =
      (G.filter (fun X => X ∩ P = Ha)).card + (G.filter (fun X => X ∩ P = Hb)).card +
        (G.filter (fun X => X ∩ P = Hc)).card + (G.filter (fun X => X ∩ P = Hd)).card →
      (∀ y ∈ E, t ≤ s + r + ((G.filter (fun X => X ∩ P = Ha ∧ y ∈ X)).card +
        (G.filter (fun X => X ∩ P = Hb ∧ y ∈ X)).card +
        (G.filter (fun X => X ∩ P = Hc ∧ y ∈ X)).card +
        (G.filter (fun X => X ∩ P = Hd ∧ y ∈ X)).card)) →
      13000 ≤ ((G.filter (fun X => X ∩ P = Ha)).filter (Ta ⊆ ·)).card →
      13000 ≤ ((G.filter (fun X => X ∩ P = Hb)).filter (Tb ⊆ ·)).card →
      (∀ y ∈ E \ Ta, (G.filter (fun X => X ∩ P = Ha ∧ y ∈ X)).card +
        ((G.filter (fun X => X ∩ P = Ha)).filter (Ta ⊆ ·)).card ≤ (G.filter (fun X => X ∩ P = Ha)).card + s) →
      (∀ y ∈ E \ Tb, (G.filter (fun X => X ∩ P = Hb ∧ y ∈ X)).card +
        ((G.filter (fun X => X ∩ P = Hb)).filter (Tb ⊆ ·)).card ≤ (G.filter (fun X => X ∩ P = Hb)).card + s) →
      ((G.filter (fun X => X ∩ P = Ha)).filter (Ta ⊆ ·)).card +
        ((G.filter (fun X => X ∩ P = Hb)).filter (Tb ⊆ ·)).card + p ≤ t + 3 * s := by
    intro Ha Hb Hc Hd Ta Tb haℒ hbℒ hneab hsum_a htot_y hfa hfb hoffa hoffb
    obtain ⟨y, hyE, hynot⟩ := not_subset.1 (hno_cov haℒ hbℒ hneab hfa hfb)
    have hya := hoffa y (mem_sdiff.2 ⟨hyE, fun h => hynot (mem_union_left _ h)⟩)
    have hyb := hoffb y (mem_sdiff.2 ⟨hyE, fun h => hynot (mem_union_right _ h)⟩)
    have hyc : (G.filter (fun X => X ∩ P = Hc ∧ y ∈ X)).card ≤ (G.filter (fun X => X ∩ P = Hc)).card :=
      card_le_card fun X hX => mem_filter.2 ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2.1⟩
    have hyd : (G.filter (fun X => X ∩ P = Hd ∧ y ∈ X)).card ≤ (G.filter (fun X => X ∩ P = Hd)).card :=
      card_le_card fun X hX => mem_filter.2 ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2.1⟩
    have hty := htot_y y hyE
    omega
  have hp12 : f₁ + f₂ + p ≤ t + 3 * s := hpair_ineq (Hc := H₃) (Hd := H₄) h1ℒ h2ℒ hne12 rfl htot_all hf1_ge hf2_ge hf1_off hf2_off
  have hp13 : f₁ + f₃ + p ≤ t + 3 * s := hpair_ineq (Hc := H₂) (Hd := H₄) h1ℒ h3ℒ hne13 (by omega)
    (fun y hy => by have := htot_all y hy; omega) hf1_ge hf3_ge hf1_off hf3_off
  have hp14 : f₁ + f₄ + p ≤ t + 3 * s := hpair_ineq (Hc := H₂) (Hd := H₃) h1ℒ h4ℒ hne14 (by omega)
    (fun y hy => by have := htot_all y hy; omega) hf1_ge hf4_ge hf1_off hf4_off
  have hp23 : f₂ + f₃ + p ≤ t + 3 * s := hpair_ineq (Hc := H₁) (Hd := H₄) h2ℒ h3ℒ hne23 (by omega)
    (fun y hy => by have := htot_all y hy; omega) hf2_ge hf3_ge hf2_off hf3_off
  have hp24 : f₂ + f₄ + p ≤ t + 3 * s := hpair_ineq (Hc := H₁) (Hd := H₃) h2ℒ h4ℒ hne24 (by omega)
    (fun y hy => by have := htot_all y hy; omega) hf2_ge hf4_ge hf2_off hf4_off
  have hp34 : f₃ + f₄ + p ≤ t + 3 * s := hpair_ineq (Hc := H₁) (Hd := H₂) h3ℒ h4ℒ hne34 (by omega)
    (fun y hy => by have := htot_all y hy; omega) hf3_ge hf4_ge hf3_off hf4_off
  -- Lower bound `f₁ + f₂ + f₃ + f₄ ≥ t - r - s` by picking `y₀ ∈ E`, and finish in pure `ℕ`!
  have hEne : E.Nonempty := by
    have hneP : P ≠ U := fun e => hnorm.noTop (e ▸ hP)
    exact sdiff_nonempty.2 (fun hsub => hneP (Subset.antisymm (hnorm.subset P hP) hsub))
  obtain ⟨y₀, hy₀E⟩ := hEne
  have hf_sum_lo : t ≤ s + r + (f₁ + f₂ + f₃ + f₄) := by
    have h1 := htot_all y₀ hy₀E
    have m1 := hf1_max y₀ hy₀E
    have m2 := hf2_max y₀ hy₀E
    have m3 := hf3_max y₀ hy₀E
    have m4 := hf4_max y₀ hy₀E
    omega
  -- Pure `ℕ` contradiction:
  -- `f₁ + f₂ + f₃ + f₄ + 2 * p ≤ 2 * t + 6 * s`, `34 * t + 16 * r ≤ 51 * p`, `t ≤ s + r + ∑ f`,
  -- giving `17 * (t - p) ≤ r + 119 * s ≤ 320,000 + 289,646 = 609,646`, vs `17 * 0.31 * 437,000 > 2,300,000`!
  omega

/-! ## Unconditional high-mass bridge: `F.card ≤ 38 * n` (`t ≤ 19 n`) for `n ≥ 23,000` -/

/-- **Unconditional high-mass bridge (`frankl-23000-high-mass.md`):**
Every minimum height-6 Frankl counterexample `F` with ground size `n ≥ 23,000` satisfies
`|F| ≤ 38 n` (equivalently `t = |F| / 2 ≤ 19 n`). -/
theorem isMinimum_high_mass_bound {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F)
    (hn : 23000 ≤ (FranklHeightSix.ground F).card) :
    F.card ≤ 38 * (FranklHeightSix.ground F).card := by
  by_contra hgt
  push Not at hgt
  have heven : 2 * (F.card / 2) = F.card := hF.even_card
  have ht19 : 19 * (FranklHeightSix.ground F).card < F.card / 2 := by omega
  obtain ⟨hnorm, hGcard, _, _, ht_freq⟩ := isMinimum_complement_params hF
  have hcap69 : ∀ P ∈ complementFamily F, chainRank (complementFamily F) P = 3 →
      (occurs (complementFamily F) P : ℝ) < (69 / 100 : ℝ) * (F.card / 2 : ℕ) :=
    fun P hP hrP => isMinimum_rank_three_occupancy_cap_69 hF (by omega) hP hrP
  obtain ⟨hℒ_ge1, hℒ_le4, hℒ_cop, hℒ_ext⟩ := HighMassLines.high_mass_near_cover_lines hF hn ht19
  set ℒ := (complementFamily F).filter (fun L => chainRank (complementFamily F) L = 2 ∧ 71 ≤ L.card)
  rcases (show ℒ.card = 1 ∨ ℒ.card = 2 ∨ ℒ.card = 3 ∨ ℒ.card = 4 by omega) with h1 | h2 | h3 | h4
  · -- `|ℒ| = 1`: single line `H` covers `≥ n - 2434 ≥ 0.865 n`, contradicting `one_line_cap_865`.
    obtain ⟨H, hℒeq⟩ := card_eq_one.1 h1
    have hHℒ : H ∈ ℒ := hℒeq ▸ mem_singleton_self H
    have hH := mem_filter.1 hHℒ
    rw [hℒeq, singleton_biUnion, id_eq] at hℒ_ext
    have hHU := hnorm.subset H hH.1
    have hcs := card_sdiff_add_card_eq_card hHU
    exact HighMassLowCover.one_line_cap_865 hF hn ht19 hH.1 hH.2.1 (by omega)
  · -- `|ℒ| = 2`: two lines `H₁ ≠ H₂`, either coplanar (`two_coplanar_excluded_8841`) or noncoplanar (`two_noncoplanar_excluded`).
    obtain ⟨H₁, H₂, hne12, hℒeq⟩ := card_eq_two.1 h2
    have h1 := mem_filter.1 (show H₁ ∈ ℒ from hℒeq ▸ mem_insert_self H₁ _)
    have h2 := mem_filter.1 (show H₂ ∈ ℒ from hℒeq ▸ by simp)
    rw [hℒeq] at hℒ_ext
    have hbi : ({H₁, H₂} : Finset (Finset ℕ)).biUnion id = H₁ ∪ H₂ := by simp
    rw [hbi] at hℒ_ext
    by_cases hcop : ∃ P ∈ complementFamily F, chainRank (complementFamily F) P = 3 ∧ H₁ ⊆ P ∧ H₂ ⊆ P
    · obtain ⟨P, hPG, hrP, h1P, h2P⟩ := hcop
      have hs₁ := isMinimum_long_line_singletons hF h1.1 h1.2.1 (by omega)
      have hs₂ := isMinimum_long_line_singletons hF h2.1 h2.2.1 (by omega)
      have hlt1 : 1000 * H₁.card < 865 * (FranklHeightSix.ground F).card := by
        by_contra hge; exact HighMassLowCover.one_line_cap_865 hF hn ht19 h1.1 h1.2.1 (by omega)
      have hlt2 : 1000 * H₂.card < 865 * (FranklHeightSix.ground F).card := by
        by_contra hge; exact HighMassLowCover.one_line_cap_865 hF hn ht19 h2.1 h2.2.1 (by omega)
      have hcs := card_sdiff_add_card_eq_card (union_subset (hnorm.subset H₁ h1.1) (hnorm.subset H₂ h2.1))
      exact two_coplanar_excluded_8841 hnorm hGcard ht_freq hn hPG hrP
        h1.1 h1.2.1 h1P hs₁ hlt1 h2.1 h2.2.1 h2P hs₂ hlt2 hne12 (by omega)
    · push Not at hcop
      exact HighMassLowCover.two_noncoplanar_excluded hF hn ht19 h1.1 h1.2.1 h1.2.2
        h2.1 h2.2.1 h2.2.2 hne12 (fun P hPG hrP ⟨a, b⟩ => hcop P hPG hrP a b) hℒ_ext
  · -- `|ℒ| = 3`: three coplanar lines `H₁, H₂, H₃ ⊆ P`.
    obtain ⟨P, hPG, hrP, hsubP⟩ := hℒ_cop (by omega)
    obtain ⟨H₁, H₂, H₃, hne12, hne13, hne23, hℒeq⟩ := card_eq_three.1 h3
    have h1ℒ : H₁ ∈ ℒ := hℒeq ▸ by simp
    have h2ℒ : H₂ ∈ ℒ := hℒeq ▸ by simp
    have h3ℒ : H₃ ∈ ℒ := hℒeq ▸ by simp
    have h1 := mem_filter.1 h1ℒ
    have h2 := mem_filter.1 h2ℒ
    have h3 := mem_filter.1 h3ℒ
    have hs₁ := isMinimum_long_line_singletons hF h1.1 h1.2.1 (by omega)
    have hs₂ := isMinimum_long_line_singletons hF h2.1 h2.2.1 (by omega)
    have hs₃ := isMinimum_long_line_singletons hF h3.1 h3.2.1 (by omega)
    have hbi : ℒ.biUnion id = H₁ ∪ H₂ ∪ H₃ := by rw [hℒeq]; simp [union_assoc]
    rw [hbi] at hℒ_ext
    have hlt_865 : ∀ H ∈ ℒ, 1000 * H.card < 865 * (FranklHeightSix.ground F).card := fun H hH => by
      by_contra hge
      exact HighMassLowCover.one_line_cap_865 hF hn ht19 (mem_filter.1 hH).1 (mem_filter.1 hH).2.1 (by omega)
    have hdrop : ∀ {Ha Hb Hc : Finset ℕ}, Ha ∈ ℒ → Hb ∈ ℒ → Ha ≠ Hb →
        H₁ ∪ H₂ ∪ H₃ = Ha ∪ Hb ∪ Hc → 100 * Hc.card < (FranklHeightSix.ground F).card → False := by
      intro Ha Hb Hc haℒ hbℒ hneab heqU hsmall
      have ha := mem_filter.1 haℒ
      have hb := mem_filter.1 hbℒ
      have hcs := card_sdiff_add_card_eq_card (union_subset (union_subset (hnorm.subset H₁ h1.1)
        (hnorm.subset H₂ h2.1)) (hnorm.subset H₃ h3.1))
      have hule : (H₁ ∪ H₂ ∪ H₃).card ≤ (Ha ∪ Hb).card + Hc.card := by
        rw [heqU]; exact card_union_le (Ha ∪ Hb) Hc
      exact two_coplanar_excluded_8841 hnorm hGcard ht_freq hn hPG hrP
        ha.1 ha.2.1 (hsubP Ha haℒ) (isMinimum_long_line_singletons hF ha.1 ha.2.1 (by omega)) (hlt_865 Ha haℒ)
        hb.1 hb.2.1 (hsubP Hb hbℒ) (isMinimum_long_line_singletons hF hb.1 hb.2.1 (by omega)) (hlt_865 Hb hbℒ)
        hneab (by omega)
    by_cases hk1 : (FranklHeightSix.ground F).card ≤ 100 * H₁.card
    · by_cases hk2 : (FranklHeightSix.ground F).card ≤ 100 * H₂.card
      · by_cases hk3 : (FranklHeightSix.ground F).card ≤ 100 * H₃.card
        · exact three_coplanar_all_large_excluded hnorm hGcard ht_freq hn ht19 hPG hrP (hcap69 P hPG hrP)
            h1.1 h1.2.1 (hsubP H₁ h1ℒ) hs₁ hk1
            h2.1 h2.2.1 (hsubP H₂ h2ℒ) hs₂ hk2
            h3.1 h3.2.1 (hsubP H₃ h3ℒ) hs₃ hk3
            hne12 hne13 hne23 hℒ_ext
        · exact hdrop h1ℒ h2ℒ hne12 rfl (by omega)
      · exact hdrop h1ℒ h3ℒ hne13 (by ext z; simp; tauto) (by omega)
    · exact hdrop h2ℒ h3ℒ hne23 (by ext z; simp; tauto) (by omega)
  · -- `|ℒ| = 4`: four coplanar lines `H₁, H₂, H₃, H₄ ⊆ P`.
    obtain ⟨P, hPG, hrP, hsubP⟩ := hℒ_cop (by omega)
    have hex4 : ∃ H₁ H₂ H₃ H₄, H₁ ≠ H₂ ∧ H₁ ≠ H₃ ∧ H₁ ≠ H₄ ∧ H₂ ≠ H₃ ∧ H₂ ≠ H₄ ∧ H₃ ≠ H₄ ∧
        ℒ = {H₁, H₂, H₃, H₄} := by
      obtain ⟨H₁, hH₁ℒ⟩ := card_pos.1 (by omega : 0 < ℒ.card)
      have h3e : (ℒ.erase H₁).card = 3 := by rw [card_erase_of_mem hH₁ℒ]; omega
      obtain ⟨H₂, H₃, H₄, hne23, hne24, hne34, heq3⟩ := card_eq_three.1 h3e
      have hnot1 : H₁ ∉ ℒ.erase H₁ := notMem_erase H₁ ℒ
      rw [heq3] at hnot1
      simp only [mem_insert, mem_singleton, not_or] at hnot1
      refine ⟨H₁, H₂, H₃, H₄, hnot1.1, hnot1.2.1, hnot1.2.2, hne23, hne24, hne34, ?_⟩
      rw [← insert_erase hH₁ℒ, heq3]
    obtain ⟨H₁, H₂, H₃, H₄, hne12, hne13, hne14, hne23, hne24, hne34, hℒeq⟩ := hex4
    have h1ℒ : H₁ ∈ ℒ := hℒeq ▸ by simp
    have h2ℒ : H₂ ∈ ℒ := hℒeq ▸ by simp
    have h3ℒ : H₃ ∈ ℒ := hℒeq ▸ by simp
    have h4ℒ : H₄ ∈ ℒ := hℒeq ▸ by simp
    have h1 := mem_filter.1 h1ℒ
    have h2 := mem_filter.1 h2ℒ
    have h3 := mem_filter.1 h3ℒ
    have h4 := mem_filter.1 h4ℒ
    have hbi : ℒ.biUnion id = H₁ ∪ H₂ ∪ H₃ ∪ H₄ := by rw [hℒeq]; simp [union_assoc]
    rw [hbi] at hℒ_ext
    exact four_coplanar_excluded hnorm hGcard ht_freq hn hPG hrP (hcap69 P hPG hrP)
      h1.1 h1.2.1 (hsubP H₁ h1ℒ) (isMinimum_long_line_singletons hF h1.1 h1.2.1 (by omega)) h1.2.2
      h2.1 h2.2.1 (hsubP H₂ h2ℒ) (isMinimum_long_line_singletons hF h2.1 h2.2.1 (by omega)) h2.2.2
      h3.1 h3.2.1 (hsubP H₃ h3ℒ) (isMinimum_long_line_singletons hF h3.1 h3.2.1 (by omega)) h3.2.2
      h4.1 h4.2.1 (hsubP H₄ h4ℒ) (isMinimum_long_line_singletons hF h4.1 h4.2.1 (by omega)) h4.2.2
      hne12 hne13 hne14 hne23 hne24 hne34 hℒ_ext

end HighMassCoplanar

end FranklHeightSixRestrictions
