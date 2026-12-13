import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import MathProofs.FranklHeightSix.Main

/-!
# Normalized complement model and bridge from PR #138 (`FranklHeightSix`)

Defines the shared intersection-closed normalized complement framework used across
PR #147 (`InterClosed`, `occurs`, `pointOccurs`, `Normalized`, exact chain-length rank
`chainRank`), and proves that taking complements inside `U = ground F` maps every
`FranklHeightSix.Counterexample 6 F` to a normalized rank-at-most-5 intersection-closed
family with `∅ ∈ G`, `U ∉ G`, half-frequency `|G| ≤ 2 · pointOccurs G x`, and exact
chain rank `chainRank G`. For `FranklHeightSix.IsMinimum 6 F` over `ℕ`, PR #138's
unconditional `FranklHeightSix.headline` additionally yields `|G| = 2t` with `t ≥ 2n + 5`
and `n ≥ 12`.
-/

namespace FranklHeightSixRestrictions

open Finset

variable {α : Type*} [DecidableEq α]

/-- `F` is closed under binary intersections. -/
def InterClosed (F : Finset (Finset α)) : Prop :=
  ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ∩ B ∈ F

/-- Number of members of `F` containing a subset `S`. -/
def occurs (F : Finset (Finset α)) (S : Finset α) : ℕ :=
  (F.filter (S ⊆ ·)).card

/-- Number of members of `F` containing a point `x`. -/
def pointOccurs (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter (x ∈ ·)).card

/-- Normalized height-six intersection-closed complement family:
`F ⊆ 𝒫(U)` is intersection-closed with `∅ ∈ F`, `U ∉ F`, every point `x ∈ U` occurring in
at least half of `F`, and a strictly monotone rank function `r` bounded by `5`. -/
structure Normalized (F : Finset (Finset α)) (U : Finset α) (r : Finset α → ℕ) : Prop where
  closed : InterClosed F
  mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B
  top : ∀ A ∈ F, r A ≤ 5
  subset : ∀ A ∈ F, A ⊆ U
  zero : ∅ ∈ F
  noTop : U ∉ F
  half : ∀ x ∈ U, F.card ≤ 2 * pointOccurs F x

/-! ## Exact chain-length rank in a finite set family -/

/-- Set of cardinalities of strict chains in `F` strictly below `A`. -/
noncomputable def chainRankSet (F : Finset (Finset α)) (A : Finset α) : Finset ℕ := by
  classical
  exact (F.powerset.filter (fun C : Finset (Finset α) =>
    IsChain (· ⊆ ·) (C : Set (Finset α)) ∧ ∀ X ∈ C, X ⊂ A)).image Finset.card

theorem chainRankSet_nonempty (F : Finset (Finset α)) (A : Finset α) :
    (chainRankSet F A).Nonempty := by
  classical
  refine ⟨0, mem_image.2 ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), ?_, by simp⟩, rfl⟩⟩
  simp [IsChain]

/-- The exact chain rank `chainRank F A` is the maximum number of strict inclusions
`C₀ ⊂ C₁ ⊂ ⋯ ⊂ C_k = A` inside `F` (so `chainRank F ∅ = 0` when `∅ ∈ F`). -/
noncomputable def chainRank (F : Finset (Finset α)) (A : Finset α) : ℕ :=
  (chainRankSet F A).max' (chainRankSet_nonempty F A)

/-- Any strict chain of members of `F` strictly below `A` has cardinality at most
`chainRank F A`. -/
theorem card_le_chainRank {F C : Finset (Finset α)} {A : Finset α}
    (hCF : C ⊆ F) (hch : IsChain (· ⊆ ·) (C : Set (Finset α)))
    (hsub : ∀ X ∈ C, X ⊂ A) :
    C.card ≤ chainRank F A := by
  classical
  refine Finset.le_max' (chainRankSet F A) C.card ?_
  exact mem_image.2 ⟨C, mem_filter.2 ⟨mem_powerset.2 hCF, hch, hsub⟩, rfl⟩

/-- There exists a chain `C ⊆ F` of strict subsets of `A` realizing `C.card = chainRank F A`. -/
theorem exists_chain_eq_chainRank (F : Finset (Finset α)) (A : Finset α) :
    ∃ C ⊆ F, IsChain (· ⊆ ·) (C : Set (Finset α)) ∧ (∀ X ∈ C, X ⊂ A) ∧ C.card = chainRank F A := by
  classical
  have hmem : chainRank F A ∈ chainRankSet F A :=
    Finset.max'_mem (chainRankSet F A) (chainRankSet_nonempty F A)
  rcases mem_image.1 hmem with ⟨C, hC, hCm⟩
  rcases mem_filter.1 hC with ⟨hCF, hch, hsub⟩
  exact ⟨C, mem_powerset.1 hCF, hch, hsub, hCm⟩

theorem chainRank_empty (F : Finset (Finset α)) : chainRank F ∅ = 0 := by
  obtain ⟨C, _, _, hsub, hcard⟩ := exists_chain_eq_chainRank F ∅
  have hC : C = ∅ := by
    by_contra hne
    obtain ⟨X, hX⟩ := nonempty_iff_ne_empty.2 hne
    exact Finset.not_ssubset_empty X (hsub X hX)
  simpa [hC] using hcard.symm

theorem chainRank_strictMono {F : Finset (Finset α)} {A B : Finset α}
    (hA : A ∈ F) (hAB : A ⊂ B) :
    chainRank F A < chainRank F B := by
  obtain ⟨C, hCF, hch, hsub, hcard⟩ := exists_chain_eq_chainRank F A
  have hAnot : A ∉ C := fun h => (hsub A h).ne rfl
  let C' := insert A C
  have hC'F : C' ⊆ F := insert_subset_iff.2 ⟨hA, hCF⟩
  have hC'ch : IsChain (· ⊆ ·) (C' : Set (Finset α)) :=
    FranklHeightSix.isChain_insert_top hch (fun X hX => (hsub X hX).subset)
  have hC'sub : ∀ X ∈ C', X ⊂ B := by
    intro X hX
    rcases mem_insert.1 hX with rfl | hXC
    · exact hAB
    · exact (hsub X hXC).trans hAB
  have hle := card_le_chainRank hC'F hC'ch hC'sub
  rw [card_insert_of_notMem hAnot, hcard] at hle
  omega

/-- Every member of `F` with `chainRank F A = k` has at least `k` proper closed subsets in `F`. -/
theorem chainRank_le_properSubsets_card {F : Finset (Finset α)} {A : Finset α} :
    chainRank F A ≤ (F.filter (· ⊂ A)).card := by
  obtain ⟨C, hCF, _, hsub, hcard⟩ := exists_chain_eq_chainRank F A
  rw [← hcard]
  exact card_le_card (fun X hX => mem_filter.2 ⟨hCF hX, hsub X hX⟩)

theorem chainRank_le_of_heightLE {F : Finset (Finset α)} {h : ℕ}
    (hh : FranklHeightSix.HeightLE F h) {A : Finset α} (hA : A ∈ F) :
    chainRank F A + 1 ≤ h := by
  obtain ⟨C, hCF, hch, hsub, hcard⟩ := exists_chain_eq_chainRank F A
  have hAnot : A ∉ C := fun h => (hsub A h).ne rfl
  have hle := hh (insert A C) (insert_subset_iff.2 ⟨hA, hCF⟩)
    (FranklHeightSix.isChain_insert_top hch (fun X hX => (hsub X hX).subset))
  rw [card_insert_of_notMem hAnot, hcard] at hle
  exact hle

/-! ## Complement bridge from `FranklHeightSix.Counterexample` / `IsMinimum` -/

/-- The complement family `G = { U \ A | A ∈ F }` inside `U = ground F`. -/
def complementFamily (F : Finset (Finset α)) : Finset (Finset α) :=
  F.image (fun A => FranklHeightSix.ground F \ A)

theorem complementFamily_card (F : Finset (Finset α)) :
    (complementFamily F).card = F.card := by
  refine card_image_of_injOn ?_
  intro A hA B hB hEq
  dsimp only at hEq
  have hAU : A ⊆ FranklHeightSix.ground F := FranklHeightSix.subset_ground hA
  have hBU : B ⊆ FranklHeightSix.ground F := FranklHeightSix.subset_ground hB
  rw [← Finset.sdiff_sdiff_eq_self hAU, ← Finset.sdiff_sdiff_eq_self hBU, hEq]

theorem complementFamily_interClosed {F : Finset (Finset α)} (huc : FranklHeightSix.UnionClosed F) :
    InterClosed (complementFamily F) := by
  intro X Y hX hY
  rcases mem_image.1 hX with ⟨A, hA, rfl⟩
  rcases mem_image.1 hY with ⟨B, hB, rfl⟩
  refine mem_image.2 ⟨A ∪ B, huc A hA B hB, ?_⟩
  ext z
  simp only [mem_sdiff, mem_union, mem_inter, not_or]
  tauto

theorem complementFamily_heightLE {F : Finset (Finset α)} {h : ℕ}
    (hh : FranklHeightSix.HeightLE F h) :
    FranklHeightSix.HeightLE (complementFamily F) h := by
  intro C hCG hch
  let U := FranklHeightSix.ground F
  let C' := C.image (fun X => U \ X)
  have hC'F : C' ⊆ F := by
    intro A hA
    rcases mem_image.1 hA with ⟨X, hXC, rfl⟩
    rcases mem_image.1 (hCG hXC) with ⟨B, hBF, rfl⟩
    have hBU : B ⊆ U := FranklHeightSix.subset_ground hBF
    rwa [Finset.sdiff_sdiff_eq_self hBU]
  have hC'ch : IsChain (· ⊆ ·) (C' : Set (Finset α)) := by
    intro A hA B hB hne
    rcases mem_image.1 hA with ⟨X, hXC, rfl⟩
    rcases mem_image.1 hB with ⟨Y, hYC, rfl⟩
    have hXY : X ≠ Y := fun he => hne (by rw [he])
    rcases hch hXC hYC hXY with hsub | hsub
    · exact Or.inr (sdiff_subset_sdiff Subset.rfl hsub)
    · exact Or.inl (sdiff_subset_sdiff Subset.rfl hsub)
  have hcard : C'.card = C.card := by
    refine card_image_of_injOn ?_
    intro X hX Y hY hEq
    dsimp only at hEq
    rcases mem_image.1 (hCG hX) with ⟨A, hAF, rfl⟩
    rcases mem_image.1 (hCG hY) with ⟨B, hBF, rfl⟩
    have hAU : A ⊆ U := FranklHeightSix.subset_ground hAF
    have hBU : B ⊆ U := FranklHeightSix.subset_ground hBF
    rw [Finset.sdiff_sdiff_eq_self hAU, Finset.sdiff_sdiff_eq_self hBU] at hEq
    rw [hEq]
  simpa [hcard] using hh C' hC'F hC'ch

theorem complementFamily_pointOccurs {F : Finset (Finset α)} {x : α}
    (hx : x ∈ FranklHeightSix.ground F) :
    pointOccurs (complementFamily F) x + FranklHeightSix.freq F x = F.card := by
  let U := FranklHeightSix.ground F
  have hfilt : (complementFamily F).filter (x ∈ ·) =
      (F.filter (x ∉ ·)).image (fun A => U \ A) := by
    ext X
    simp only [mem_filter, complementFamily, mem_image]
    constructor
    · rintro ⟨⟨A, hAF, rfl⟩, hxX⟩
      exact ⟨A, ⟨hAF, (mem_sdiff.1 hxX).2⟩, rfl⟩
    · rintro ⟨A, ⟨hAF, hxA⟩, rfl⟩
      exact ⟨⟨A, hAF, rfl⟩, mem_sdiff.2 ⟨hx, hxA⟩⟩
  have hinj : Set.InjOn (fun A => U \ A) (F.filter (x ∉ ·) : Set (Finset α)) := by
    intro A hA B hB hEq
    dsimp only at hEq
    have hAU : A ⊆ U := FranklHeightSix.subset_ground (mem_filter.1 hA).1
    have hBU : B ⊆ U := FranklHeightSix.subset_ground (mem_filter.1 hB).1
    rw [← Finset.sdiff_sdiff_eq_self hAU, ← Finset.sdiff_sdiff_eq_self hBU, hEq]
  have hcard : pointOccurs (complementFamily F) x = (F.filter (x ∉ ·)).card := by
    unfold pointOccurs
    rw [hfilt, card_image_of_injOn hinj]
  rw [hcard, add_comm]
  exact FranklHeightSix.freq_add_avoid F x

/-- Every `FranklHeightSix.Counterexample 6 F` gives a normalized rank-at-most-5
intersection-closed complement family with exact chain rank `chainRank`. -/
theorem normalized_complementFamily {F : Finset (Finset α)}
    (hF : FranklHeightSix.Counterexample 6 F) :
    Normalized (complementFamily F) (FranklHeightSix.ground F)
      (chainRank (complementFamily F)) := by
  refine ⟨complementFamily_interClosed hF.closed,
    fun _ _ hA _ hAB => chainRank_strictMono hA hAB, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    have h := chainRank_le_of_heightLE (complementFamily_heightLE hF.height) hA
    omega
  · intro A hA
    rcases mem_image.1 hA with ⟨B, _, rfl⟩
    exact sdiff_subset
  · refine mem_image.2 ⟨FranklHeightSix.ground F, hF.closed.ground_mem hF.nonempty, ?_⟩
    exact Finset.sdiff_self _
  · intro hU
    rcases mem_image.1 hU with ⟨A, hAF, hEq⟩
    have hAU : A ⊆ FranklHeightSix.ground F := FranklHeightSix.subset_ground hAF
    have hAempty : A = ∅ := by
      rw [← Finset.sdiff_sdiff_eq_self hAU, hEq, Finset.sdiff_self]
    exact (hF.members A hAF).ne_empty hAempty
  · intro x hx
    rw [complementFamily_card]
    have hsum := complementFamily_pointOccurs hx
    have hno := hF.noMajority x
    omega

/-- Combining PR #138's unconditional `FranklHeightSix.headline` and `twelve_le_ground`
with `normalized_complementFamily`: every `IsMinimum 6 F` over `ℕ` yields a normalized
complement family of exact size `2 * t` with `2 * n + 5 ≤ t`, `12 ≤ n`, and
`∀ x ∈ U, t ≤ pointOccurs G x`. -/
theorem isMinimum_complement_params {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F) :
    let G := complementFamily F
    let U := FranklHeightSix.ground F
    let t := F.card / 2
    Normalized G U (chainRank G) ∧
      G.card = 2 * t ∧
      2 * U.card + 5 ≤ t ∧
      12 ≤ U.card ∧
      ∀ x ∈ U, t ≤ pointOccurs G x := by
  dsimp only
  have hnorm := normalized_complementFamily hF.counterexample
  have heven : 2 * (F.card / 2) = F.card := hF.even_card
  have hhead : 4 * (FranklHeightSix.ground F).card + 10 ≤ F.card :=
    FranklHeightSix.headline F hF
  have h12 : 12 ≤ (FranklHeightSix.ground F).card :=
    hF.counterexample.twelve_le_ground
  refine ⟨hnorm, ?_, ?_, h12, ?_⟩
  · rw [complementFamily_card, heven]
  · omega
  · intro x hx
    have hhalf := hnorm.half x hx
    rw [complementFamily_card] at hhalf
    omega

/-! ## Shared structural lemmas for intersection-closed families -/

omit [DecidableEq α] in
/-- Partition cardinality of a finite family by a decidable predicate. -/
theorem filter_partition (F : Finset (Finset α)) (p : Finset α → Prop) [DecidablePred p] :
    (F.filter p).card + (F.filter (fun A => ¬ p A)).card = F.card :=
  Finset.card_filter_add_card_filter_not p

/-- Double counting point occurrences over a subset `B`. -/
theorem point_double_count (R : Finset (Finset α)) (B : Finset α) :
    (∑ x ∈ B, pointOccurs R x) = ∑ A ∈ R, (B ∩ A).card := by
  calc
    _ = ∑ x ∈ B, ∑ A ∈ R, (if x ∈ A then 1 else 0) := by
        simp only [pointOccurs, Finset.card_filter]
    _ = ∑ A ∈ R, ∑ x ∈ B, (if x ∈ A then 1 else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter]

/-- Every subset `s` contained in at least one member of an intersection-closed family `F`
has a unique least container in `F`. -/
theorem least_of_closed (F : Finset (Finset α)) (hc : InterClosed F)
    (s : Finset α) (hex : ∃ A ∈ F, s ⊆ A) :
    ∃ C ∈ F, s ⊆ C ∧ ∀ A ∈ F, s ⊆ A → C ⊆ A := by
  let F' := F.filter (s ⊆ ·)
  have ne : F'.Nonempty := by
    obtain ⟨A, hA, hsub⟩ := hex
    exact ⟨A, Finset.mem_filter.mpr ⟨hA, hsub⟩⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image F' Finset.card ne
  obtain ⟨hCF, hsC⟩ := Finset.mem_filter.mp hC
  refine ⟨C, hCF, hsC, ?_⟩
  intro A hA hsA
  have hCA : C ∩ A ∈ F' := Finset.mem_filter.mpr
    ⟨hc hCF hA, fun _ hx => Finset.mem_inter.mpr ⟨hsC hx, hsA hx⟩⟩
  have hEq : C ∩ A = C := Finset.eq_of_subset_of_card_le
    Finset.inter_subset_left (hmin _ hCA)
  exact hEq ▸ Finset.inter_subset_right

/-- If `A ⊆ X ⊆ B` in `F` and `r B ≤ r A + 1`, then `X = A` or `X = B`. -/
theorem rank_gap_forces_equal (F : Finset (Finset α)) (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    {A X B : Finset α} (hA : A ∈ F) (hX : X ∈ F) (hB : B ∈ F)
    (hAX : A ⊆ X) (hXB : X ⊆ B) (hr : r B ≤ r A + 1) :
    X = A ∨ X = B := by
  by_contra hn
  push Not at hn
  have t₁ := mono hA hX (Finset.ssubset_iff_subset_ne.mpr ⟨hAX, Ne.symm hn.1⟩)
  have t₂ := mono hX hB (Finset.ssubset_iff_subset_ne.mpr ⟨hXB, hn.2⟩)
  omega

/-- If `L ⊆ P`, `r P ≤ r L + 1`, and a member `A ∈ F` contains `L` plus a point of `P \ L`,
then `P ⊆ A`. -/
theorem adjoining_private_point (F : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    {L P A : Finset α} {x : α}
    (hL : L ∈ F) (hP : P ∈ F) (hA : A ∈ F)
    (hlp : L ⊆ P) (hla : L ⊆ A)
    (hxp : x ∈ P) (hxa : x ∈ A) (hxl : x ∉ L)
    (hr : r P ≤ r L + 1) : P ⊆ A := by
  have hi := hc hP hA
  have hl : L ⊆ P ∩ A := fun _ h => Finset.mem_inter.mpr ⟨hlp h, hla h⟩
  rcases rank_gap_forces_equal F r mono hL hi hP hl Finset.inter_subset_left hr with he | he
  · exact False.elim (hxl (he ▸ Finset.mem_inter.mpr ⟨hxp, hxa⟩))
  · exact he ▸ Finset.inter_subset_right

/-- Distinct containers of a member of rank at least `4` (in a rank-at-most-5 family)
have disjoint excess sets above it. -/
theorem disjoint_excess_of_rank_four (F : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (top : ∀ A ∈ F, r A ≤ 5)
    {C A B : Finset α} (hC : C ∈ F) (hA : A ∈ F) (hB : B ∈ F)
    (hCA : C ⊆ A) (hCB : C ⊆ B) (hr : 4 ≤ r C) (hne : A ≠ B) :
    Disjoint (A \ C) (B \ C) := by
  have hi := hc hA hB
  have hsub : C ⊆ A ∩ B := fun _ h => Finset.mem_inter.mpr ⟨hCA h, hCB h⟩
  have hEq : A ∩ B = C := by
    rcases rank_gap_forces_equal F r mono hC hi hA hsub Finset.inter_subset_left
        (by have := top A hA; omega) with h | h
    · exact h
    · rcases rank_gap_forces_equal F r mono hC hi hB hsub Finset.inter_subset_right
          (by have := top B hB; omega) with h' | h'
      · exact h'
      · exact False.elim (hne (h.symm.trans h'))
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [Finset.mem_sdiff] at hx hy
  exact hx.2 (hEq ▸ Finset.mem_inter.mpr ⟨hx.1, hy.1⟩)

/-- A family of containers of a rank-at-least-4 member `C` whose excesses lie in `E`
has cardinality at most `|E| + 1`. -/
theorem card_fiber_le_of_rank_four (F B : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (top : ∀ A ∈ F, r A ≤ 5)
    {C E : Finset α} (hC : C ∈ F) (hr : 4 ≤ r C)
    (hB : ∀ A ∈ B, A ∈ F ∧ C ⊆ A ∧ A \ C ⊆ E) :
    B.card ≤ E.card + 1 := by
  classical
  have ex : ∀ A ∈ B.erase C, (A \ C).Nonempty := by
    intro A hA
    have ha := Finset.mem_erase.mp hA
    have hh := (hB _ ha.2).2.1
    obtain ⟨x, hx, hx'⟩ := Finset.ssubset_iff_of_subset hh |>.mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨hh, Ne.symm ha.1⟩)
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx'⟩⟩
  have hsmall : (B.erase C).card ≤ E.card := by
    by_cases hne : (B.erase C).Nonempty
    · let x0 := (ex _ hne.choose_spec).choose
      let f (A : Finset α) : α := if h : A ∈ B.erase C then (ex A h).choose else x0
      have hf : ∀ A (hA : A ∈ B.erase C), f A ∈ A \ C := by
        intro A hA
        simp only [f, hA, ↓reduceDIte]
        exact (ex A hA).choose_spec
      apply Finset.card_le_card_of_injOn f
      · intro A hA
        exact (hB A (Finset.mem_erase.mp hA).2).2.2 (hf A hA)
      · intro A hA A' hA' he
        by_contra hneq
        have h1 := hB A (Finset.mem_erase.mp hA).2
        have h2 := hB A' (Finset.mem_erase.mp hA').2
        have hd := disjoint_excess_of_rank_four F hc r mono top hC h1.1 h2.1 h1.2.1 h2.2.1 hr hneq
        exact Finset.disjoint_left.mp hd (hf A hA) (he.symm ▸ hf A' hA')
    · have hh : B.erase C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hh]
  by_cases h : C ∈ B
  · have := Finset.card_erase_add_one h
    omega
  · have he := Finset.erase_eq_of_notMem h
    rw [he] at hsmall
    omega

end FranklHeightSixRestrictions
