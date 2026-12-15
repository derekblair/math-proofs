import MathProofs.FranklHeightSix.Minimality

/-!
# The large-closure lemma (`EXCLUDE-FLOOR.md`)

Let `F` be a minimum counterexample of height at most six and `a` a coordinate whose
*principal complement* `M_a = U \ C_a` has at least three points. Then the members avoiding
`a` have height at most three.

Proof (PR #138, "Why every actual cross complement has ≤2 points"). Suppose four members
avoiding `a` form a chain; with `C_a` on top they lie below `C_a`.
* If some member containing `a` meets `M_a` only in `a`, then `C_a ∪ {a}` is a member. A member
  meeting `M_a` in a set strictly between `{a}` and `M_a` would then give a chain of seven
  members (the chain, `C_a ∪ {a}`, `C_a ∪ A'`, `U`). So every member's trace on `M_a` is `∅`,
  `{a}` or `M_a`, and two points of `M_a \ {a}` are not separated: a contradiction.
* Otherwise deleting `a` is injective, and the image is a counterexample with the same number
  of members and a smaller universe, contradicting minimality.

-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

variable (hF : IsMinimum 6 F)
include hF

/-- **Large-closure lemma.** If the principal complement `U \ C_a` has at least three points,
the members avoiding `a` have height at most three. -/
theorem IsMinimum.avoid_heightLE_three {a : α} (ha : a ∈ ground F)
    (hM : 3 ≤ (ground F \ avoidTop F a).card) : HeightLE (F.filter (a ∉ ·)) 3 := by
  intro C hCF hC
  by_contra hlt
  push Not at hlt
  set Ca := avoidTop F a with hCa
  set M := ground F \ Ca with hMdef
  have hCaF : Ca ∈ F := hF.avoidTop_mem a
  have haM : a ∈ M := mem_sdiff.2 ⟨ha, not_mem_avoidTop a⟩
  have hgF : ground F ∈ F := hF.counterexample.closed.ground_mem hF.counterexample.nonempty
  -- the chain, with `C_a` on top, lies inside `C_a`
  have hCsub : ∀ A ∈ C, A ⊆ Ca := fun A hA =>
    subset_avoidTop (mem_filter.1 (hCF hA)).1 (mem_filter.1 (hCF hA)).2
  have hCa_avoid : ∀ A ∈ insert Ca C, a ∉ A := by
    intro A hA
    rcases mem_insert.1 hA with rfl | hA
    · exact not_mem_avoidTop a
    · exact (mem_filter.1 (hCF hA)).2
  have hC' : IsChain (· ⊆ ·) ((insert Ca C : Finset (Finset α)) : Set (Finset α)) :=
    isChain_insert_top hC hCsub
  have hC'sub : ∀ A ∈ insert Ca C, A ⊆ Ca := by
    intro A hA; rcases mem_insert.1 hA with rfl | hA
    · exact subset_rfl
    · exact hCsub A hA
  have hC'F : insert Ca C ⊆ F := by
    intro A hA; rcases mem_insert.1 hA with rfl | hA
    · exact hCaF
    · exact (mem_filter.1 (hCF hA)).1
  have hC'card : 4 ≤ (insert Ca C).card := hlt.trans_le (card_le_card (subset_insert _ _))
  -- Step 1: no member containing `a` meets `M_a` only in `a`
  have step1 : ¬ ∃ A₁ ∈ F, a ∈ A₁ ∧ ∀ b ∈ A₁, b ∈ M → b = a := by
    rintro ⟨A₁, hA₁, haA₁, htr⟩
    set K := Ca ∪ A₁ with hK
    have hKF : K ∈ F := hF.counterexample.closed _ hCaF _ hA₁
    -- every member containing `a` has trace `{a}` or `M_a`
    have dich : ∀ A' ∈ F, a ∈ A' → (∀ b ∈ A', b ∈ M → b = a) ∨ M ⊆ A' := by
      intro A' hA' haA'
      by_contra hno
      push Not at hno
      obtain ⟨⟨b, hbA', hbM, hba⟩, hnsub⟩ := hno
      obtain ⟨c, hcM, hcA'⟩ := not_subset.1 hnsub
      set L := Ca ∪ A' with hL
      have hLF : L ∈ F := hF.counterexample.closed _ hCaF _ hA'
      have hbCa : b ∉ Ca := (mem_sdiff.1 hbM).2
      have hcCa : c ∉ Ca := (mem_sdiff.1 hcM).2
      have hKL : K ⊆ L := by
        intro z hz
        rcases mem_union.1 hz with hz | hz
        · exact mem_union_left _ hz
        · by_cases hzM : z ∈ M
          · rw [htr z hz hzM]; exact mem_union_right _ haA'
          · exact mem_union_left _ (by
              by_contra hzCa
              exact hzM (mem_sdiff.2 ⟨subset_ground hA₁ hz, hzCa⟩))
      have hbK : b ∉ K := by
        rw [mem_union, not_or]; exact ⟨hbCa, fun hbA₁ => hba (htr b hbA₁ hbM)⟩
      have hbL : b ∈ L := mem_union_right _ hbA'
      have hcL : c ∉ L := by rw [mem_union, not_or]; exact ⟨hcCa, hcA'⟩
      have hLg : L ⊆ ground F := subset_ground hLF
      have hLne : L ≠ ground F := fun e => hcL (e ▸ (mem_sdiff.1 hcM).1)
      have hKne : K ≠ L := fun e => hbK (e ▸ hbL)
      have hKg : K ≠ ground F := fun e => hLne (Subset.antisymm hLg (e ▸ hKL))
      have haK : a ∈ K := mem_union_right _ haA₁
      have haL : a ∈ L := mem_union_right _ haA'
      have hCaK : Ca ⊆ K := subset_union_left
      -- the seven-chain
      let D := insert (ground F) (insert L (insert K (insert Ca C)))
      have hKn : K ∉ insert Ca C := fun h => hCa_avoid K h haK
      have hLn : L ∉ insert K (insert Ca C) := by
        rw [mem_insert, not_or]; exact ⟨hKne.symm, fun h => hCa_avoid L h haL⟩
      have hgn : ground F ∉ insert L (insert K (insert Ca C)) := by
        rw [mem_insert, mem_insert, not_or, not_or]
        exact ⟨hLne.symm, hKg.symm, fun h => hCa_avoid _ h ha⟩
      have hDcard : D.card = (insert Ca C).card + 3 := by
        simp only [D, card_insert_of_notMem hgn, card_insert_of_notMem hLn,
          card_insert_of_notMem hKn]
      have hDch : IsChain (· ⊆ ·) (D : Set (Finset α)) := by
        have h1 := isChain_insert_top hC' fun A hA => (hC'sub A hA).trans hCaK
        have h2 := isChain_insert_top h1 fun A hA => by
          rcases mem_insert.1 hA with rfl | hA
          · exact hKL
          · exact ((hC'sub A hA).trans hCaK).trans hKL
        exact isChain_insert_top h2 fun A hA => by
          rcases mem_insert.1 hA with rfl | hA
          · exact hLg
          · rcases mem_insert.1 hA with rfl | hA
            · exact subset_ground hKF
            · exact subset_ground (hC'F hA)
      have hDF : D ⊆ F := by
        intro A hA
        simp only [D, mem_insert] at hA
        rcases hA with rfl | rfl | rfl | hA
        · exact hgF
        · exact hLF
        · exact hKF
        · exact hC'F (mem_insert.2 hA)
      have := hF.counterexample.height D hDF hDch
      omega
    -- two points of `M_a \ {a}` are then not separated
    have h2 : 1 < (M.erase a).card := by rw [card_erase_of_mem haM]; omega
    obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.1 h2
    obtain ⟨hba, hbM⟩ := mem_erase.1 hb
    obtain ⟨hca, hcM⟩ := mem_erase.1 hc
    obtain ⟨A, hA, hsep⟩ := hF.separating b (mem_sdiff.1 hbM).1 c (mem_sdiff.1 hcM).1 hbc
    apply hsep
    by_cases haA : a ∈ A
    · rcases dich A hA haA with htrA | hMA
      · exact iff_of_false (fun h => hba (htrA b h hbM)) (fun h => hca (htrA c h hcM))
      · exact iff_of_true (hMA hbM) (hMA hcM)
    · have hAsub := subset_avoidTop hA haA
      exact iff_of_false (fun h => (mem_sdiff.1 hbM).2 (hAsub h))
        (fun h => (mem_sdiff.1 hcM).2 (hAsub h))
  -- Step 2: deleting `a` is injective
  push Not at step1
  have hinj : Set.InjOn (·.erase a) (F : Set (Finset α)) := by
    have key : ∀ A ∈ F, ∀ B ∈ F, a ∈ A → a ∉ B → A.erase a ≠ B.erase a := by
      intro A hA B hB haA haB hAB
      obtain ⟨b, hbA, hbM, hba⟩ := step1 A hA haA
      have hbB : b ∈ B := by
        have : b ∈ A.erase a := mem_erase.2 ⟨hba, hbA⟩
        rw [hAB] at this; exact mem_of_mem_erase this
      exact (mem_sdiff.1 hbM).2 (subset_avoidTop hB haB hbB)
    intro A hA B hB hAB
    have hA' := mem_coe.1 hA
    have hB' := mem_coe.1 hB
    simp only at hAB
    by_cases haA : a ∈ A <;> by_cases haB : a ∈ B
    · rw [← insert_erase haA, ← insert_erase haB, hAB]
    · exact absurd hAB (key A hA' B hB' haA haB)
    · exact absurd hAB.symm (key B hB' A hA' haB haA)
    · rwa [erase_eq_of_notMem haA, erase_eq_of_notMem haB] at hAB
  have hsing : ({a} : Finset α) ∉ F := fun h1 => by
    have := hF.counterexample.three_le_card h1; simp at this
  have hG := hF.counterexample.image_erase hinj hsing
  have hle := hF.ground_le _ hG (card_image_of_injOn hinj)
  rw [ground_image_erase, card_erase_of_mem ha] at hle
  have := card_pos.2 ⟨a, ha⟩
  omega

end FranklHeightSix
