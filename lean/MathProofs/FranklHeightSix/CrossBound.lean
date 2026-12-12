import MathProofs.FranklHeightSix.Height
import MathProofs.FranklHeightSix.LargeClosure
import MathProofs.FranklHeightSix.Staircase

/-!
# Deficit cancellation and the cross-complement bound (`EXCLUDE-FLOOR.md`)

*Deficit cancellation.* For every coordinate `z`, an undominated coordinate `w` occurring in
every member that contains `z` misses at most one staircase member. Comparing `w` with `z`
gives `δ_z ≥ c_z - 1`, where `δ_z = t - f(z)` and `c_z` is the number of staircase members
missing `z`. In the form used here:
`2 f(z) + 2n ≤ |F| + 2 f_S(z) + 4`, with `f_S(z)` the number of staircase members containing `z`.

*Cross-complement bound* ("Why every actual cross complement has ≤2 points"). For a floor pair
`x, y`, let `X` contain `x` but not `y` and `Y` contain `y` (in the paper also not `x`). Then
`U \ (X ∪ Y)` has at most two points. The union `X ∪ Y` is a staircase member, so it is `U` or
some `C_a`.
In the second case suppose `|U \ C_a| ≥ 3`. Then the members avoiding `a` have height at most
three (large-closure lemma), so at most one of them avoids both `x` and `y`, at most
`|C_a| - 1` contain `x` but not `y`, and at most `|C_a| - 1` contain `y` but not `x`. Counting
the members avoiding `a` and using deficit cancellation at `a` gives `|F| ≤ 4|C_a| ≤ 4n - 12`,
against Tian's `|F| ≥ 4n - 2`.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {h : ℕ} {F : Finset (Finset α)}

/-- If every member containing `z` contains `w`, the extra members of `w` are counted exactly. -/
theorem freq_dom_split {G : Finset (Finset α)} {w z : α} (hdom : ∀ A ∈ G, z ∈ A → w ∈ A) :
    freq G w = freq G z + (G.filter (fun A => w ∈ A ∧ z ∉ A)).card := by
  have hs := card_filter_split G (w ∈ ·) (z ∈ ·)
  have e : G.filter (fun A => w ∈ A ∧ z ∈ A) = G.filter (z ∈ ·) := by
    ext A; simp only [mem_filter]
    exact ⟨fun ⟨hA, _, hz⟩ => ⟨hA, hz⟩, fun ⟨hA, hz⟩ => ⟨hA, hdom A hA hz, hz⟩⟩
  rw [e] at hs; unfold freq; omega

/-- An undominated coordinate misses at most one staircase member. -/
theorem stair_filter_not_mem_subset {x y w : α} (hw : w ∈ ground F) (huw : Undominated F w) :
    (stair F x y).filter (w ∉ ·) ⊆ {avoidTop F w} := by
  intro A hA
  obtain ⟨hAS, hwA⟩ := mem_filter.1 hA
  rw [mem_singleton]
  rcases mem_insert.1 hAS with rfl | hAS
  · exact absurd hw hwA
  · obtain ⟨b, hb, rfl⟩ := mem_image.1 hAS
    have hbg := mem_of_mem_erase (mem_of_mem_erase hb)
    by_contra hne
    exact hwA (huw b hbg fun e => hne (e ▸ rfl))

section Minimum

variable (hF : IsMinimum h F)
include hF

/-- **Deficit cancellation**: `2 f(z) + 2n ≤ |F| + 2 f_S(z) + 4` for every coordinate `z`. -/
theorem IsMinimum.stair_deficit {x y z : α} (hx : x ∈ ground F) (hy : y ∈ ground F)
    (hxy : x ≠ y) (hz : z ∈ ground F) :
    2 * freq F z + 2 * (ground F).card ≤ F.card + 2 * freq (stair F x y) z + 4 := by
  obtain ⟨w, hw, huw, hdom⟩ := hF.exists_undominated_dom hz
  have hmiss := card_le_card (stair_filter_not_mem_subset (x := x) (y := y) hw huw)
  rw [card_singleton] at hmiss
  have hsplitS := freq_add_avoid (stair F x y) w
  have hS := hF.card_stair hx hy hxy
  have hdomS : ∀ A ∈ stair F x y, z ∈ A → w ∈ A := fun A hA => hdom A (hF.stair_subset hA)
  have e1 := freq_dom_split hdom
  have e2 := freq_dom_split hdomS
  have hsub : (stair F x y).filter (fun A => w ∈ A ∧ z ∉ A) ⊆
      F.filter (fun A => w ∈ A ∧ z ∉ A) :=
    filter_subset_filter _ hF.stair_subset
  have := card_le_card hsub
  have := hF.counterexample.noMajority w
  omega

/-- Among the members avoiding `a` (of height at most three), those containing `u` but not `v`
number at most `|C_a| - 1`, when `u, v ∈ C_a`: they have height at most two below `C_a`, all
contain `u`, and live inside `C_a \ {v}`. -/
theorem IsMinimum.fiber_card_le {a u v : α} (hav : HeightLE (F.filter (a ∉ ·)) 3)
    (hu : u ∈ avoidTop F a) (hv : v ∈ avoidTop F a) (huv : u ≠ v) :
    ((F.filter (a ∉ ·)).filter (fun A => u ∈ A ∧ v ∉ A)).card + 1 ≤ (avoidTop F a).card := by
  set Q := (F.filter (a ∉ ·)).filter (fun A => u ∈ A ∧ v ∉ A) with hQ
  have hQsub : ∀ A ∈ Q, A ∈ F ∧ a ∉ A ∧ u ∈ A ∧ v ∉ A := by
    intro A hA; simp only [hQ, mem_filter] at hA; exact ⟨hA.1.1, hA.1.2, hA.2⟩
  have hcl : UnionClosed Q := by
    intro A hA B hB
    obtain ⟨hAF, haA, huA, hvA⟩ := hQsub A hA
    obtain ⟨hBF, haB, _, hvB⟩ := hQsub B hB
    simp only [hQ, mem_filter, mem_union, not_or]
    exact ⟨⟨hF.counterexample.closed _ hAF _ hBF, haA, haB⟩, Or.inl huA, hvA, hvB⟩
  have hh : HeightLE Q 2 :=
    HeightLE.of_top hav (filter_subset _ _)
      (mem_filter.2 ⟨hF.avoidTop_mem a, not_mem_avoidTop a⟩)
      (fun h => (hQsub _ h).2.2.2 hv)
      (fun A hA => subset_avoidTop (hQsub A hA).1 (hQsub A hA).2.1)
  have hle := card_le_of_heightLE_two hcl hh (K := {u}) fun A hA =>
    singleton_subset_iff.2 (hQsub A hA).2.2.1
  have hsub : ground Q \ {u} ⊆ ((avoidTop F a).erase u).erase v := by
    intro z hz
    obtain ⟨hzQ, hzu⟩ := mem_sdiff.1 hz
    obtain ⟨A, hA, hzA⟩ := mem_ground.1 hzQ
    obtain ⟨hAF, haA, _, hvA⟩ := hQsub A hA
    refine mem_erase.2 ⟨fun e => hvA (e ▸ hzA), mem_erase.2 ⟨fun e => hzu (mem_singleton.2 e), ?_⟩⟩
    exact subset_avoidTop hAF haA hzA
  have := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.2 ⟨huv.symm, hv⟩), card_erase_of_mem hu] at this
  have : 2 ≤ (avoidTop F a).card := by
    have := card_le_card (show ({u, v} : Finset α) ⊆ avoidTop F a by
      intro z hz; rcases mem_insert.1 hz with rfl | hz
      · exact hu
      · rw [mem_singleton.1 hz]; exact hv)
    rwa [card_pair huv] at this
  omega

/-- Among the members avoiding `a` (of height at most three), at most one avoids both `x` and
`y`, given a member `X` avoiding `a` that contains `x` but not `y`, and `y ∈ C_a`: below `C_a`
and the union of those members with `X`, they have height at most one. -/
theorem IsMinimum.cell00_card_le_one {a x y : α} (hav : HeightLE (F.filter (a ∉ ·)) 3)
    {X : Finset α} (hX : X ∈ F) (haX : a ∉ X) (hxX : x ∈ X) (hyX : y ∉ X)
    (hy : y ∈ avoidTop F a) :
    ((F.filter (a ∉ ·)).filter (fun A => x ∉ A ∧ y ∉ A)).card ≤ 1 := by
  set Q := (F.filter (a ∉ ·)).filter (fun A => x ∉ A ∧ y ∉ A) with hQ
  have hQsub : ∀ A ∈ Q, A ∈ F ∧ a ∉ A ∧ x ∉ A ∧ y ∉ A := by
    intro A hA; simp only [hQ, mem_filter] at hA; exact ⟨hA.1.1, hA.1.2, hA.2⟩
  have hcl : UnionClosed Q := by
    intro A hA B hB
    obtain ⟨hAF, haA, hxA, hyA⟩ := hQsub A hA
    obtain ⟨hBF, haB, hxB, hyB⟩ := hQsub B hB
    simp only [hQ, mem_filter, mem_union, not_or]
    exact ⟨⟨hF.counterexample.closed _ hAF _ hBF, haA, haB⟩, ⟨hxA, hxB⟩, hyA, hyB⟩
  rcases Q.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty]; exact Nat.zero_le _
  -- the members avoiding `a` and `y` have height at most two (below `C_a`)
  set P := (F.filter (a ∉ ·)).filter (y ∉ ·) with hP
  have hPh : HeightLE P 2 :=
    HeightLE.of_top hav (filter_subset _ _)
      (mem_filter.2 ⟨hF.avoidTop_mem a, not_mem_avoidTop a⟩)
      (fun h => (mem_filter.1 h).2 hy)
      (fun A hA => subset_avoidTop (mem_filter.1 (mem_filter.1 hA).1).1
        (mem_filter.1 (mem_filter.1 hA).1).2)
  have hQP : Q ⊆ P := fun A hA => by
    obtain ⟨hAF, haA, _, hyA⟩ := hQsub A hA
    exact mem_filter.2 ⟨mem_filter.2 ⟨hAF, haA⟩, hyA⟩
  -- the top of `Q` joined with `X` lies in `P` but not in `Q`, above every member of `Q`
  have hT := hcl.ground_mem hne
  obtain ⟨hTF, haT, _, hyT⟩ := hQsub _ hT
  have hTX : ground Q ∪ X ∈ P := by
    refine mem_filter.2 ⟨mem_filter.2 ⟨hF.counterexample.closed _ hTF _ hX, ?_⟩, ?_⟩
    · rw [mem_union, not_or]; exact ⟨haT, haX⟩
    · rw [mem_union, not_or]; exact ⟨hyT, hyX⟩
  have hQh : HeightLE Q 1 :=
    HeightLE.of_top hPh hQP hTX (fun h => (hQsub _ h).2.2.1 (mem_union_right _ hxX))
      (fun A hA => (subset_ground hA).trans subset_union_left)
  exact card_le_one_of_heightLE_one hcl hQh

end Minimum

variable (hF : IsMinimum 6 F)
include hF

/-- **Principal complements.** Let `x ≠ y` be undominated, with at most `n + 3` members
containing both. If some member contains `x` but avoids `y` and `a ≠ y`, then `C_a` misses at
most two points of the universe. Otherwise the members avoiding `a` have height at most three,
and counting them by the cells of `x, y` against deficit cancellation at `a` gives
`|F| ≤ 2|F11| + 4|C_a| - 2n + 2 ≤ 4n - 4`, below Tian's bound. -/
theorem IsMinimum.principal_card_le {x y a : α} (hx : x ∈ ground F) (hy : y ∈ ground F)
    (hxy : x ≠ y) (hux : Undominated F x) (huy : Undominated F y)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card ≤ (ground F).card + 3)
    (ha : a ∈ ground F) (hay : a ≠ y) {X : Finset α} (hX : X ∈ F) (hxX : x ∈ X) (hyX : y ∉ X)
    (haX : a ∉ X) : (ground F \ avoidTop F a).card ≤ 2 := by
  by_contra hM
  have hav := hF.avoid_heightLE_three ha (by omega)
  have hax : a ≠ x := fun e => haX (e ▸ hxX)
  have hxC : x ∈ avoidTop F a := hux a ha hax
  have hyC : y ∈ avoidTop F a := huy a ha hay
  -- the four cells of the members avoiding `a`
  have c4 := card_four_cells (F.filter (a ∉ ·)) x y
  have h11a : ((F.filter (a ∉ ·)).filter (fun A => x ∈ A ∧ y ∈ A)).card +
      freq (stair F x y) a ≤ (F.filter (fun A => x ∈ A ∧ y ∈ A)).card := by
    rw [filter_comm]
    have hS : stair F x y ⊆ F.filter (fun A => x ∈ A ∧ y ∈ A) := fun A hA =>
      mem_filter.2 ⟨hF.stair_subset hA, mem_of_mem_stair hx hy hux huy hA⟩
    have := freq_mono hS a
    have := freq_add_avoid (F.filter (fun A => x ∈ A ∧ y ∈ A)) a
    omega
  have h10 := hF.fiber_card_le hav hxC hyC hxy
  have h01 := hF.fiber_card_le hav hyC hxC hxy.symm
  have e01 : (F.filter (a ∉ ·)).filter (fun A => y ∈ A ∧ x ∉ A) =
      (F.filter (a ∉ ·)).filter (fun A => x ∉ A ∧ y ∈ A) := by
    ext A; simp [and_comm]
  rw [e01] at h01
  have h00 := hF.cell00_card_le_one hav hX haX hxX hyX hyC
  -- counts of `a`, deficit cancellation, Tian's bound
  have hPa := freq_add_avoid F a
  have hdef := hF.stair_deficit hx hy hxy ha
  have htian := hF.tian_bound
  have hC := card_sdiff_add_card_eq_card (avoidTop_subset_ground (F := F) a)
  omega

/-- **Cross-complement bound**, general form. Let `x ≠ y` be undominated, with at most `n + 3`
members containing both. If a member `X` contains `x` but not `y`, and its union with a set `Y`
is a staircase member, that union misses at most two points of the universe. -/
theorem IsMinimum.cross_card_le_of_stair {x y : α} (hx : x ∈ ground F) (hy : y ∈ ground F)
    (hxy : x ≠ y) (hux : Undominated F x) (huy : Undominated F y)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card ≤ (ground F).card + 3)
    {X Y : Finset α} (hX : X ∈ F) (hxX : x ∈ X) (hyX : y ∉ X) (hS : X ∪ Y ∈ stair F x y) :
    (ground F \ (X ∪ Y)).card ≤ 2 := by
  rcases mem_insert.1 hS with he | hS
  · rw [he, sdiff_self]; simp
  obtain ⟨a, ha, he⟩ := mem_image.1 hS
  obtain ⟨hay, -, hag⟩ := by simpa [and_assoc] using ha
  rw [← he]
  exact hF.principal_card_le hx hy hxy hux huy h11 hag hay hX hxX hyX
    fun h => not_mem_avoidTop (F := F) a (he ▸ mem_union_left _ h)

/-- **Cross-complement bound** (`EXCLUDE-FLOOR.md`). For a floor pair `x, y`, a member `X`
containing `x` but not `y` and a member `Y` containing `y` leave at most two points of the
universe uncovered (the paper states it for `Y` avoiding `x`; that is not needed). -/
theorem IsMinimum.cross_card_le {x y : α} (hp : FloorPair F x y) {X Y : Finset α} (hX : X ∈ F)
    (hxX : x ∈ X) (hyX : y ∉ X) (hY : Y ∈ F) (hyY : y ∈ Y) :
    (ground F \ (X ∪ Y)).card ≤ 2 := by
  have h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card ≤ (ground F).card + 3 := by
    have := hF.card_stair hp.x_mem hp.y_mem hp.ne
    rw [hp.both]; omega
  refine hF.cross_card_le_of_stair hp.x_mem hp.y_mem hp.ne hp.x_undom hp.y_undom h11 hX hxX hyX
    ?_
  rw [← hp.both]
  exact mem_filter.2 ⟨hF.counterexample.closed _ hX _ hY, mem_union_left _ hxX,
    mem_union_right _ hyY⟩

end FranklHeightSix
