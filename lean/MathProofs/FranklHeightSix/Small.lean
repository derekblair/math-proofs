import MathProofs.FranklHeightSix.Basic

/-!
# No member of a counterexample has fewer than three points

For a member `E` of a union-closed family of nonempty sets, `A ↦ A ∪ E` injects the members
disjoint from `E` into the members containing `E`, and misses `E` itself. For `E = {x}` this
puts `x` in a strict majority; for `E = {x, y}` it puts `x` or `y` in one (inclusion–exclusion).
So every member of a counterexample has at least three points (PR #138, `EXCLUDE-FLOOR.md`,
"No F member has size one or two"; the doubleton case is the dossier's
`ShortSetMajority.doubleton_majority`).

Adding the empty set to a counterexample keeps it union-closed and leaves no point in half of the
members (`Counterexample.insert_empty`). So the cited theorems for union-closed families apply:
the Vučković–Živković theorem gives `n ≥ 13` (`Counterexample.thirteen_le_ground`) and Vaughan's
three-sets theorem puts each point in at most two three-element members
(`Counterexample.card_triples_le_two`).
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α]

/-- Members disjoint from a member `E` are strictly fewer than members containing `E`. -/
theorem card_disjoint_lt_card_supset {F : Finset (Finset α)} (hcl : UnionClosed F)
    (hmem : ∀ A ∈ F, A.Nonempty) {E : Finset α} (hE : E ∈ F) :
    (F.filter (fun A => Disjoint A E)).card < (F.filter (fun A => E ⊆ A)).card := by
  have hmaps : Set.MapsTo (· ∪ E) (F.filter (fun A => Disjoint A E) : Set (Finset α))
      ((F.filter (fun A => E ⊆ A)).erase E : Set (Finset α)) := by
    intro A hA
    simp only [coe_filter, Set.mem_ofPred_eq, coe_erase, Set.mem_sdiff,
      Set.mem_singleton_iff] at hA ⊢
    refine ⟨⟨hcl _ hA.1 _ hE, subset_union_right⟩, fun h => ?_⟩
    obtain ⟨a, ha⟩ := hmem A hA.1
    have : a ∈ E := h ▸ mem_union_left E ha
    exact disjoint_left.1 hA.2 ha this
  have hinj : Set.InjOn (· ∪ E) (F.filter (fun A => Disjoint A E) : Set (Finset α)) := by
    intro A hA B hB hAB
    simp only [coe_filter, Set.mem_ofPred_eq] at hA hB hAB
    ext a
    constructor
    · intro ha
      have : a ∈ B ∪ E := hAB ▸ mem_union_left E ha
      exact (mem_union.1 this).resolve_right (disjoint_left.1 hA.2 ha)
    · intro ha
      have : a ∈ A ∪ E := hAB.symm ▸ mem_union_left E ha
      exact (mem_union.1 this).resolve_right (disjoint_left.1 hB.2 ha)
  have hle := card_le_card_of_injOn _ hmaps hinj
  have hEmem : E ∈ F.filter (fun A => E ⊆ A) := mem_filter.2 ⟨hE, subset_rfl⟩
  rw [card_erase_of_mem hEmem] at hle
  have := card_pos.2 ⟨E, hEmem⟩
  omega

variable {h : ℕ} {F : Finset (Finset α)}

/-- Every member of a counterexample has at least three points. -/
theorem Counterexample.three_le_card (hF : Counterexample h F) {E : Finset α} (hE : E ∈ F) :
    3 ≤ E.card := by
  by_contra hlt
  have hpos := card_pos.2 (hF.members E hE)
  have key := card_disjoint_lt_card_supset hF.closed hF.members hE
  rcases (show E.card = 1 ∨ E.card = 2 by omega) with hc | hc
  · obtain ⟨x, rfl⟩ := card_eq_one.1 hc
    have h1 : F.filter (fun A => Disjoint A {x}) = F.filter (x ∉ ·) := by
      ext A; simp [disjoint_singleton_right]
    have h2 : F.filter (fun A => ({x} : Finset α) ⊆ A) = F.filter (x ∈ ·) := by
      ext A; simp
    rw [h1, h2] at key
    have := freq_add_avoid F x
    have := hF.noMajority x
    unfold freq at *
    omega
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hc
    have h1 : F.filter (fun A => Disjoint A {x, y}) = F.filter (fun A => x ∉ A ∧ y ∉ A) := by
      ext A; simp [disjoint_insert_right, disjoint_singleton_right]
    have h2 : F.filter (fun A => ({x, y} : Finset α) ⊆ A) = F.filter (fun A => x ∈ A ∧ y ∈ A) := by
      ext A; simp [insert_subset_iff]
    rw [h1, h2] at key
    -- inclusion–exclusion for the two coordinates
    have hu := card_union_add_card_inter (F.filter (x ∈ ·)) (F.filter (y ∈ ·))
    rw [← filter_or, ← filter_and] at hu
    have hc := card_filter_add_card_filter_not (s := F) (fun A => x ∈ A ∨ y ∈ A)
    have hnot : F.filter (fun A => ¬(x ∈ A ∨ y ∈ A)) = F.filter (fun A => x ∉ A ∧ y ∉ A) := by
      ext A; simp [not_or]
    rw [hnot] at hc
    have := hF.noMajority x
    have := hF.noMajority y
    unfold freq at *
    omega

/-- A counterexample whose universe has `n` points has height at most `n - 2`. -/
theorem Counterexample.heightLE_ground (hF : Counterexample h F) :
    HeightLE F ((ground F).card - 2) := by
  have := heightLE_of_card_bounds (F := F) (lo := 3) (hi := (ground F).card)
    (fun A hA => hF.three_le_card hA) (fun A hA => card_le_card (subset_ground hA))
  simpa [show (ground F).card + 1 - 3 = (ground F).card - 2 by omega] using this

/-- Under the height-five theorem, a counterexample of height at most six over `ℕ` has a
universe of at least eight points. -/
theorem Counterexample.eight_le_ground (H5 : HeightFive) {F : Finset (Finset ℕ)}
    (hF : Counterexample 6 F) : 8 ≤ (ground F).card := by
  by_contra hlt
  have h5 : HeightLE F 5 := fun C hC hch => (hF.heightLE_ground C hC hch).trans (by omega)
  exact H5 F ⟨hF.nonempty, hF.members, hF.closed, h5, hF.noMajority⟩

/-- Adding the empty set to a counterexample gives a union-closed family on the same universe in
which no point lies in half of the members. -/
theorem Counterexample.insert_empty (hF : Counterexample h F) :
    UnionClosed (insert ∅ F) ∧ ground (insert ∅ F) = ground F ∧
      ∀ x, ¬ (insert ∅ F).card ≤ 2 * freq (insert ∅ F) x := by
  have h0 : (∅ : Finset α) ∉ F := fun h0 => (hF.members ∅ h0).ne_empty rfl
  refine ⟨?_, by simp [ground], fun x hx => ?_⟩
  · intro A hA B hB
    rw [mem_insert] at hA hB
    rcases hA with rfl | hA <;> rcases hB with rfl | hB
    · simp
    · rw [empty_union]; exact mem_insert_of_mem hB
    · rw [union_empty]; exact mem_insert_of_mem hA
    · exact mem_insert_of_mem (hF.closed A hA B hB)
  · have hfx : freq (insert ∅ F) x = freq F x := by
      unfold freq
      rw [filter_insert]
      simp
    rw [card_insert_of_notMem h0, hfx] at hx
    have := hF.noMajority x
    omega

/-- Under the Vučković–Živković theorem, a counterexample over `ℕ` has a universe of at least
thirteen points: adding the empty set gives a union-closed family on the same universe in which
no point lies in half of the members (`s4/EXCLUDE-S4.md`, "applied after adding the empty set"). -/
theorem Counterexample.thirteen_le_ground (VZ : FranklTwelve) {F : Finset (Finset ℕ)}
    (hF : Counterexample h F) : 13 ≤ (ground F).card := by
  by_contra hlt
  obtain ⟨hcl, hg, hno⟩ := hF.insert_empty
  obtain ⟨A, hA⟩ := hF.nonempty
  obtain ⟨x, hx⟩ := VZ (insert ∅ F) hcl ⟨A, mem_insert_of_mem hA, hF.members A hA⟩
    (by rw [hg]; omega)
  exact hno x hx

/-- Under Vaughan's three-sets theorem, each point of a counterexample over `ℕ` lies in at most two
of its three-element members: three of them would give, after adding the empty set, a point in
half of the members (`s4/ONE-EXCEPTION.md`: "the published Vaughan theorem limits each point to at
most two triples"). -/
theorem Counterexample.card_triples_le_two (VT : VaughanThree) {F : Finset (Finset ℕ)}
    (hF : Counterexample h F) (a : ℕ) : (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2 := by
  by_contra hlt
  obtain ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩ := two_lt_card.1 (not_le.1 hlt)
  obtain ⟨hAF, hA3, haA⟩ := mem_filter.1 hA
  obtain ⟨hBF, hB3, haB⟩ := mem_filter.1 hB
  obtain ⟨hCF, hC3, haC⟩ := mem_filter.1 hC
  obtain ⟨hcl, -, hno⟩ := hF.insert_empty
  obtain ⟨x, hx⟩ := VT (insert ∅ F) hcl a A (mem_insert_of_mem hAF) B (mem_insert_of_mem hBF) C
    (mem_insert_of_mem hCF) hAB hAC hBC hA3 hB3 hC3 haA haB haC
  exact hno x hx

end FranklHeightSix
