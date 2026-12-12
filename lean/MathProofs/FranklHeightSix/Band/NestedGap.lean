import MathProofs.FranklHeightSix.Band.NestedGap.Scalar
import MathProofs.FranklHeightSix.Band.TwoZero

/-!
# Nested exceptional members with a gap of at least five

Take a `TwoZero` pair, with the extra members `E'` strictly inside `E`. Suppose the smaller
member `E'` is realized as a cross union and misses at least three points. Let `Q = E \ E'` be
the gap. Every member `A` of the family that is not inside `E'` makes `E' ∪ A` either the other
extra member `E` or a staircase member. In the first case `A` contains every point of `Q`; in the
second it misses at most two points of `Q`, by the cross-complement bound.

The three-cell frequency of each point of `Q` is at most `r + 3`, where `r = n + k - 1` is the
original single-cell size. Hence active rows miss at most two points of `Q`, and double counting
gives `(K - 2)(A + B + C) ≤ K(r + 3)`, with `K = |Q|`. The nested height chain gives `d ≤ 1`
and `u + v + l ≤ n`. These are incompatible with `K ≥ 5` (`nested_gap_arith`), with no finite
arithmetic check. This is a simpler unweighted form of the dossier's weighted gap-five argument
(`s4/ONE-LARGE-REALIZED.md`, `s5/S5-NESTED-AND-ONE.md`).
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

/-- The rectangle of the smaller nested member has union equal to that member. -/
theorem union_eq_nested (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hsub : E' ⊂ E) (hlarge : 3 ≤ (ground F \ E').card)
    {X Y : Finset α} (hX : X ∈ F₁₀) (hY : Y ∈ F₀₁)
    (hXE : X ⊆ E') (hYE : Y ⊆ E') : X ∪ Y = E' := by
  have hm := union_mem_both hF hX hY
  rw [ht.both] at hm
  rcases mem_insert.1 hm with hE | hm
  · have hEE : E ⊆ E' := by rw [← hE]; exact union_subset hXE hYE
    exact (hsub.2 hEE).elim
  rcases mem_insert.1 hm with hE' | hstair
  · exact hE'
  · have hsmall := ht.toBandPair.pair_le_two hF (by rw [ht.card_both hF]; omega) hX hstair
    rw [filter_not_mem_and] at hsmall
    have hmiss : ground F \ E' ⊆ ground F \ (X ∪ Y) := by
      intro z hz
      obtain ⟨hzU, hzE⟩ := mem_sdiff.1 hz
      exact mem_sdiff.2 ⟨hzU, by rw [mem_union, not_or]; exact ⟨fun h => hzE (hXE h),
        fun h => hzE (hYE h)⟩⟩
    have := card_le_card hmiss
    omega

/-- The members strictly inside the smaller nested member have height at most two. -/
theorem heightLE_of_nested (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hsub : E' ⊂ E) : HeightLE (F.filter (· ⊂ E')) 2 := by
  have hE'mem : E' ∈ F₁₁ := by rw [ht.both]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hEmem : E ∈ F₁₁ := by rw [ht.both]; exact mem_insert_self _ _
  obtain ⟨hE'F, hxE', hyE'⟩ := mem_filter.1 hE'mem
  obtain ⟨hEF, hxE, hyE⟩ := mem_filter.1 hEmem
  obtain ⟨a, haU, haE⟩ : ∃ a ∈ ground F, a ∉ E := by
    by_contra hall
    push Not at hall
    refine ht.not_stair ?_
    rw [subset_antisymm (subset_ground hEF) hall]
    unfold stair
    exact mem_insert_self _ _
  have hC : E ⊂ avoidTop F a := Finset.ssubset_iff_subset_ne.2
    ⟨subset_avoidTop hEF haE, fun heq => ht.not_stair (by
      rw [heq]
      unfold stair
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_erase.2 ⟨fun e => haE (e ▸ hyE),
        mem_erase.2 ⟨fun e => haE (e ▸ hxE), haU⟩⟩)))⟩
  have hCU : avoidTop F a ⊂ ground F := Finset.ssubset_iff_subset_ne.2
    ⟨avoidTop_subset_ground a, avoidTop_ne_ground haU⟩
  refine HeightLE.of_tops [E', E, avoidTop F a, ground F] (k := 2) ?_ ?_ (filter_subset _ _) ?_
    ?_
  · simpa using hF.counterexample.height
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact hE'F
    · exact hEF
    · exact hF.avoidTop_mem a
    · exact hF.counterexample.closed.ground_mem hF.counterexample.nonempty
  · intro A hA B hB
    have hAE' := (mem_filter.1 hA).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact hAE'
    · exact hAE'.trans hsub
    · exact (hAE'.trans hsub).trans hC
    · exact ((hAE'.trans hsub).trans hC).trans hCU
  · have hEE' : E' ⊂ E := hsub
    have hEC : E ⊂ avoidTop F a := hC
    have hE'C : E' ⊂ avoidTop F a := hsub.trans hC
    have hE'U : E' ⊂ ground F := hE'C.trans hCU
    have hEU : E ⊂ ground F := hC.trans hCU
    exact List.pairwise_cons.2 ⟨by
      intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl
      · exact hEE'
      · exact hE'C
      · exact hE'U,
      List.pairwise_cons.2 ⟨by
        intro B hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact hEC
        · exact hEU,
        List.pairwise_cons.2 ⟨by
          intro B hB
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
          rcases hB with rfl
          exact hCU,
          List.pairwise_singleton _ _⟩⟩⟩

/-- The rectangle sides of the smaller nested member have total size at most `n - l`. -/
theorem sides_of_nested (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hsub : E' ⊂ E) (hlarge : 3 ≤ (ground F \ E').card) :
    ((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card +
      (ground F \ E').card ≤ (ground F).card := by
  have hE'mem : E' ∈ F₁₁ := by rw [ht.both]; exact mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨hE'F, hxE', hyE'⟩ := mem_filter.1 hE'mem
  have hbelow := ht.heightLE_of_nested hF hsub
  have hRX : HeightLE ((F₁₀).filter (fun A => A ⊆ E')) 2 := hbelow.mono fun X hX => by
    obtain ⟨hX10, hXE⟩ := mem_filter.1 hX
    obtain ⟨hXF, -, hyX⟩ := mem_filter.1 hX10
    exact mem_filter.2 ⟨hXF, Finset.ssubset_iff_subset_ne.2 ⟨hXE, fun e => hyX (e ▸ hyE')⟩⟩
  have hRY : HeightLE ((F₀₁).filter (fun A => A ⊆ E')) 2 := hbelow.mono fun Y hY => by
    obtain ⟨hY01, hYE⟩ := mem_filter.1 hY
    obtain ⟨hYF, hxY, -⟩ := mem_filter.1 hY01
    exact mem_filter.2 ⟨hYF, Finset.ssubset_iff_subset_ne.2 ⟨hYE, fun e => hxY (e ▸ hxE')⟩⟩
  have hclX : UnionClosed ((F₁₀).filter (fun A => A ⊆ E')) :=
    (hF.counterexample.closed.mono_filter _ fun A B hA hB => by
      simp only [mem_union, not_or]; exact ⟨Or.inl hA.1, hA.2, hB.2⟩).mono_filter _
      fun _ _ hA hB => union_subset hA hB
  have hclY : UnionClosed ((F₀₁).filter (fun A => A ⊆ E')) :=
    (hF.counterexample.closed.mono_filter _ fun A B hA hB => by
      simp only [mem_union, not_or]; exact ⟨⟨hA.1, hB.1⟩, Or.inl hA.2⟩).mono_filter _
      fun _ _ hA hB => union_subset hA hB
  have hdj : Disjoint (((E'.erase x).erase y).filter
      (fun z => ∃ X ∈ (F₁₀).filter (fun A => A ⊆ E'), z ∉ X))
      (((E'.erase x).erase y).filter (fun z => ∃ Y ∈ (F₀₁).filter (fun A => A ⊆ E'), z ∉ Y)) := by
    rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨hzE', X, hX, hzX⟩ := mem_filter.1 hz1
    obtain ⟨-, Y, hY, hzY⟩ := mem_filter.1 hz2
    obtain ⟨hX10, hXE⟩ := mem_filter.1 hX
    obtain ⟨hY01, hYE⟩ := mem_filter.1 hY
    have hU := ht.union_eq_nested hF hsub hlarge hX10 hY01 hXE hYE
    have hzE : z ∈ E' := mem_of_mem_erase (mem_of_mem_erase hzE')
    rw [← hU, mem_union] at hzE
    rcases hzE with h' | h'
    · exact hzX h'
    · exact hzY h'
  have su := card_le_side hclX hRX (fun X hX => (mem_filter.1 hX).2)
    (fun _ _ X' hX' _ => (mem_filter.1 (mem_filter.1 hX').1).2.1)
    (fun X hX _ _ hyX => absurd hyX (mem_filter.1 (mem_filter.1 hX).1).2.2)
  have sv := card_le_side hclY hRY (fun Y hY => (mem_filter.1 hY).2)
    (fun Y hY _ _ hxY => absurd hxY (mem_filter.1 (mem_filter.1 hY).1).2.1)
    (fun _ _ Y' hY' _ => (mem_filter.1 (mem_filter.1 hY').1).2.2)
  have hQ := card_le_card (union_subset
    (filter_subset (fun z => ∃ X ∈ (F₁₀).filter (fun A => A ⊆ E'), z ∉ X) ((E'.erase x).erase y))
    (filter_subset (fun z => ∃ Y ∈ (F₀₁).filter (fun A => A ⊆ E'), z ∉ Y) ((E'.erase x).erase y)))
  rw [card_union_of_disjoint hdj,
    card_erase_of_mem (mem_erase.2 ⟨ht.ne.symm, hyE'⟩), card_erase_of_mem hxE'] at hQ
  have hcard := card_sdiff_add_card_eq_card (subset_ground hE'F)
  have h2 : 2 ≤ E'.card := by
    have hp := card_le_card (show ({x, y} : Finset α) ⊆ E' by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact hxE'
      · rw [mem_singleton.1 hz]; exact hyE')
    rwa [card_pair ht.ne] at hp
  omega

/-- The `00` members inside the smaller nested member form a family of at most one member. -/
theorem card_D00_nested_le_one (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hsub : E' ⊂ E) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E') :
    ((F₀₀).filter (fun A => A ⊆ E')).card ≤ 1 := by
  have hE'mem : E' ∈ F₁₁ := by rw [ht.both]; exact mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨-, hxE', hyE'⟩ := mem_filter.1 hE'mem
  obtain ⟨hX₀F, hxX₀, hyX₀⟩ := mem_filter.1 hX₀
  have hbelow := ht.heightLE_of_nested hF hsub
  have hsubD : (F₀₀).filter (fun A => A ⊆ E') ⊆ F.filter (· ⊂ E') := by
    intro A hA
    obtain ⟨hA00, hAE⟩ := mem_filter.1 hA
    obtain ⟨hAF, -, hyA⟩ := mem_filter.1 hA00
    exact mem_filter.2 ⟨hAF, Finset.ssubset_iff_subset_ne.2 ⟨hAE, fun e => hyA (e ▸ hyE')⟩⟩
  have hD : HeightLE ((F₀₀).filter (fun A => A ⊆ E')) 1 := by
    refine HeightLE.of_lift hbelow hsubD (fun A => A ∪ X₀) fun A hA => ?_
    obtain ⟨hA00, hAE⟩ := mem_filter.1 hA
    obtain ⟨hAF, -, hyA⟩ := mem_filter.1 hA00
    refine ⟨mem_filter.2 ⟨hF.counterexample.closed _ hAF _ hX₀F,
      Finset.ssubset_iff_subset_ne.2 ⟨union_subset hAE hX₀E, fun e => ?_⟩⟩, fun hm => ?_,
      subset_union_left⟩
    · have hy' : y ∈ A ∪ X₀ := e ▸ hyE'
      rcases mem_union.1 hy' with h' | h'
      · exact hyA h'
      · exact hyX₀ h'
    · exact (mem_filter.1 (mem_filter.1 hm).1).2.1 (mem_union_right _ hxX₀)
  have hcl : UnionClosed ((F₀₀).filter (fun A => A ⊆ E')) :=
    (hF.counterexample.closed.mono_filter _ fun A B hA hB => by
      simp only [mem_union, not_or]; exact ⟨⟨hA.1, hB.1⟩, hA.2, hB.2⟩).mono_filter _
      fun _ _ hA hB => union_subset hA hB
  exact card_le_one_of_heightLE_one hcl hD

/-- Two extra members are incomparable, or their nested gap has at most four points. -/
def NestedGapSmall (E E' : Finset α) : Prop :=
  (E ⊆ E' → (E' \ E).card ≤ 4) ∧ (E' ⊆ E → (E \ E').card ≤ 4)

/-- A nested gap of at least five is impossible. -/
theorem nested_gap_five_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (hsub : E' ⊂ E) (hlarge : 3 ≤ (ground F \ E').card)
    {X₀ Y₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (_hY₀ : Y₀ ∈ F₀₁) (hreal : X₀ ∪ Y₀ = E')
    (hgap : 5 ≤ (E \ E').card) : False := by
  have hE'mem : E' ∈ F₁₁ := by rw [ht.both]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hEmem : E ∈ F₁₁ := by rw [ht.both]; exact mem_insert_self _ _
  obtain ⟨hE'F, hxE', hyE'⟩ := mem_filter.1 hE'mem
  obtain ⟨hEF, -⟩ := mem_filter.1 hEmem
  obtain ⟨hX₀F, hxX₀, hyX₀⟩ := mem_filter.1 hX₀
  let Q := E \ E'
  have hQground : Q ⊆ ground F := by
    intro z hz
    exact subset_ground hEF (mem_sdiff.1 hz).1
  have htrace : ∀ A ∈ F, ¬ A ⊆ E' → (Q.filter (fun z => z ∉ A)).card ≤ 2 := by
    intro A hA hact
    have hm : E' ∪ A ∈ F₁₁ := mem_filter.2 ⟨hF.counterexample.closed _ hE'F _ hA,
      mem_union_left _ hxE', mem_union_left _ hyE'⟩
    rw [ht.both] at hm
    rcases mem_insert.1 hm with hE | hm
    · have hempty : Q.filter (fun z => z ∉ A) = ∅ := by
        apply filter_eq_empty_iff.2
        intro z hzQ hzA
        obtain ⟨hzE, hzE'⟩ := mem_sdiff.1 hzQ
        have hzU : z ∈ E' ∪ A := hE ▸ hzE
        rcases mem_union.1 hzU with h' | h'
        · exact hzE' h'
        · exact hzA h'
      rw [hempty, card_empty]
      exact Nat.zero_le _
    rcases mem_insert.1 hm with hE' | hstair
    · exact (hact (by rw [← hE']; exact subset_union_right)).elim
    · have hS : X₀ ∪ (Y₀ ∪ A) ∈ stair F x y := by
        rw [← union_assoc, hreal]
        exact hstair
      refine le_trans (card_le_card ?_) (hF.cross_card_le_of_stair ht.x_mem ht.y_mem ht.ne
        ht.x_undom ht.y_undom (by rw [ht.card_both hF]; omega) hX₀F hxX₀ hyX₀ hS)
      intro z hz
      obtain ⟨hzQ, hzA⟩ := mem_filter.1 hz
      obtain ⟨hzE, hzE'⟩ := mem_sdiff.1 hzQ
      have hzU := hQground (mem_sdiff.2 ⟨hzE, hzE'⟩)
      refine mem_sdiff.2 ⟨hzU, ?_⟩
      rw [mem_union, not_or]
      refine ⟨?_, ?_⟩
      · exact fun hzX => hzE' (hreal ▸ mem_union_left _ hzX)
      · rw [mem_union, not_or]
        exact ⟨fun hzY => hzE' (hreal ▸ mem_union_right _ hzY), hzA⟩
  have hpresent : ∀ A ∈ F, ¬ A ⊆ E' → Q.card - 2 ≤ (Q ∩ A).card := by
    intro A hA hact
    have hsplit := card_filter_add_card_filter_not (s := Q) (fun z => z ∈ A)
    have ht := htrace A hA hact
    rw [filter_mem_eq_inter] at hsplit
    omega
  have hlower : ∀ T : Finset (Finset α), (∀ A ∈ T, A ∈ F ∧ ¬ A ⊆ E') →
      (Q.card - 2) * T.card ≤ ∑ z ∈ Q, freq T z := by
    intro T hT
    rw [sum_freq_eq_sum_card_inter]
    have h := card_nsmul_le_sum T (fun A => (Q ∩ A).card) (Q.card - 2) fun A hA =>
      hpresent A (hT A hA).1 (hT A hA).2
    simpa [smul_eq_mul, mul_comm] using h
  have hpoint : ∀ z ∈ ground F,
      freq F₁₀ z + freq F₀₁ z + freq F₀₀ z ≤ (ground F).card + k - 1 + 3 := by
    intro z hz
    have hp := ht.toBandPair.point hF hz
    have hs := freq_mono (ht.toBandPair.stair_subset_both hF) z
    omega
  have hupper : ∑ z ∈ Q, (freq F₀₀ z + freq F₁₀ z + freq F₀₁ z) ≤
      Q.card * ((ground F).card + k - 1 + 3) := by
    calc
      ∑ z ∈ Q, (freq F₀₀ z + freq F₁₀ z + freq F₀₁ z) ≤
          ∑ _z ∈ Q, ((ground F).card + k - 1 + 3) := by
        refine sum_le_sum fun z hz => ?_
        have hp := hpoint z (hQground hz)
        omega
      _ = Q.card * ((ground F).card + k - 1 + 3) := by rw [sum_const, smul_eq_mul]
  have i00 : (Q.card - 2) * ((F₀₀).filter (fun A => ¬ A ⊆ E')).card ≤
      ∑ z ∈ Q, freq F₀₀ z := by
    refine (hlower ((F₀₀).filter (fun A => ¬ A ⊆ E')) fun A hA => ?_).trans ?_
    · obtain ⟨hA00, hact⟩ := mem_filter.1 hA
      exact ⟨(mem_filter.1 hA00).1, hact⟩
    · exact sum_le_sum fun z _ => freq_mono (filter_subset _ _) z
  have i10 : (Q.card - 2) * ((F₁₀).filter (fun A => ¬ A ⊆ E')).card ≤
      ∑ z ∈ Q, freq F₁₀ z := by
    refine (hlower ((F₁₀).filter (fun A => ¬ A ⊆ E')) fun A hA => ?_).trans ?_
    · obtain ⟨hA10, hact⟩ := mem_filter.1 hA
      exact ⟨(mem_filter.1 hA10).1, hact⟩
    · exact sum_le_sum fun z _ => freq_mono (filter_subset _ _) z
  have i01 : (Q.card - 2) * ((F₀₁).filter (fun A => ¬ A ⊆ E')).card ≤
      ∑ z ∈ Q, freq F₀₁ z := by
    refine (hlower ((F₀₁).filter (fun A => ¬ A ⊆ E')) fun A hA => ?_).trans ?_
    · obtain ⟨hA01, hact⟩ := mem_filter.1 hA
      exact ⟨(mem_filter.1 hA01).1, hact⟩
    · exact sum_le_sum fun z _ => freq_mono (filter_subset _ _) z
  have hinc : (Q.card - 2) *
      (((F₀₀).filter (fun A => ¬ A ⊆ E')).card + ((F₁₀).filter (fun A => ¬ A ⊆ E')).card +
        ((F₀₁).filter (fun A => ¬ A ⊆ E')).card) ≤
      Q.card * ((ground F).card + k - 1 + 3) := by
    calc
      (Q.card - 2) * (((F₀₀).filter (fun A => ¬ A ⊆ E')).card +
          ((F₁₀).filter (fun A => ¬ A ⊆ E')).card + ((F₀₁).filter (fun A => ¬ A ⊆ E')).card) =
          (Q.card - 2) * ((F₀₀).filter (fun A => ¬ A ⊆ E')).card +
          (Q.card - 2) * ((F₁₀).filter (fun A => ¬ A ⊆ E')).card +
          (Q.card - 2) * ((F₀₁).filter (fun A => ¬ A ⊆ E')).card := by ring
      _ ≤ (∑ z ∈ Q, freq F₀₀ z) + (∑ z ∈ Q, freq F₁₀ z) + (∑ z ∈ Q, freq F₀₁ z) :=
        Nat.add_le_add (Nat.add_le_add i00 i10) i01
      _ = ∑ z ∈ Q, (freq F₀₀ z + freq F₁₀ z + freq F₀₁ z) := by
        rw [sum_add_distrib, sum_add_distrib]
      _ ≤ Q.card * ((ground F).card + k - 1 + 3) := hupper
  have hd := ht.card_D00_nested_le_one hF hsub hX₀ (hreal ▸ subset_union_left)
  have hsides := ht.sides_of_nested hF hsub hlarge
  have c00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
  have c10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
  have c01 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E')
  rw [ht.c00] at c00
  exact nested_gap_arith h13 hk3 hk4 rfl hgap hd hlarge hsides (by omega)
    (by have := ht.c10; omega) (by have := ht.c01; omega) hinc

/-- Every `TwoZero` pair is incomparable or has nested gap at most four. -/
theorem nestedGapSmall (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card) : NestedGapSmall E E' := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, X₂, hX₂, Y₂, hY₂, hne, h1, h2⟩ :=
    ht.two_large hF hk3 hk4 h13
  have hcross : ∀ {X Y : Finset α}, X ∈ F₁₀ → Y ∈ F₀₁ →
      3 ≤ (ground F \ (X ∪ Y)).card → X ∪ Y = E ∨ X ∪ Y = E' := by
    intro X Y hX hY hlarge
    have hm := union_mem_both hF hX hY
    rw [ht.both] at hm
    rcases mem_insert.1 hm with hE | hm
    · exact Or.inl hE
    rcases mem_insert.1 hm with hE' | hstair
    · exact Or.inr hE'
    · have hs := ht.toBandPair.pair_le_two hF (by rw [ht.card_both hF]; omega) hX hstair
      rw [filter_not_mem_and] at hs
      omega
  have hreal : ∃ A ∈ F₁₀, ∃ B ∈ F₀₁, A ∪ B = E ∧
      ∃ C ∈ F₁₀, ∃ D ∈ F₀₁, C ∪ D = E' ∧
        3 ≤ (ground F \ E).card ∧ 3 ≤ (ground F \ E').card := by
    rcases hcross hX₁ hY₁ h1 with h1E | h1E' <;> rcases hcross hX₂ hY₂ h2 with h2E | h2E'
    · exact (hne (h1E.trans h2E.symm)).elim
    · exact ⟨X₁, hX₁, Y₁, hY₁, h1E, X₂, hX₂, Y₂, hY₂, h2E',
        by rwa [← h1E], by rwa [← h2E']⟩
    · exact ⟨X₂, hX₂, Y₂, hY₂, h2E, X₁, hX₁, Y₁, hY₁, h1E',
        by rwa [← h2E], by rwa [← h1E']⟩
    · exact (hne (h1E'.trans h2E'.symm)).elim
  obtain ⟨A, hA, B, hB, hrealE, C, hC, D, hD, hrealE', hlargeE, hlargeE'⟩ := hreal
  constructor
  · intro hEE
    by_contra hle
    have h5 : 5 ≤ (E' \ E).card := by omega
    have hstrict : E ⊂ E' := Finset.ssubset_iff_subset_ne.2 ⟨hEE, by
      rintro rfl
      simp at h5⟩
    exact ht.swap.nested_gap_five_absurd hF hk3 hk4 h13 hstrict hlargeE hA hB hrealE h5
  · intro hEE
    by_contra hle
    have h5 : 5 ≤ (E \ E').card := by omega
    have hstrict : E' ⊂ E := Finset.ssubset_iff_subset_ne.2 ⟨hEE, by
      rintro rfl
      simp at h5⟩
    exact ht.nested_gap_five_absurd hF hk3 hk4 h13 hstrict hlargeE' hC hD hrealE' h5

end TwoZero

end FranklHeightSix
