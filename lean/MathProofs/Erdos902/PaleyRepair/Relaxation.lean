import MathProofs.Erdos902.PaleyRepair.Profile
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sigma

/-!
# The covering relaxation

Let `U` be a tournament on `V` with property `S_4`, obtained from `T` by reversing at most 20
arcs. For a centre `w`, `Gset U w ⊆ M w` is the set of tails `x` of the arcs `x → w` of `T`
that `U` reverses.

* The reversed arcs `(x, w)` with `x ∈ Gset U w` are distinct, so
  `Σ_w |Gset U w| ≤ 20` (`sum_card_Gset_le`).
* A `U`-dominator `w` of a hole `H` must reverse every arc of `T` from `H` into `w`, so
  `need w H ⊆ Gset U w`; hence `330 ≤ Σ_w cov w (Gset U w)` (`holes_card_le_sum_cov`).
* If every `|Gset U w| ≤ 15`, then `profile_bound` bounds each term by the table, and the
  knapsack lemma `no_cover330_from_table` of `CoverBudget` gives a total below 330.

**Theorem (`exists_big_gain`).** Some centre `w` has `|Gset U w| ≥ 16`.
-/

namespace PaleyRepair

open Classical in
/-- The tails `x ∈ M w` of the arcs `x → w` of `T` that are reversed in `U`. -/
noncomputable def Gset (U : V → V → Prop) (w : V) : Finset V := (M w).filter fun x => U w x

theorem mem_Gset {U : V → V → Prop} {w x : V} : x ∈ Gset U w ↔ x ∈ M w ∧ U w x := by
  classical
  unfold Gset
  exact Finset.mem_filter

theorem Gset_subset_M (U : V → V → Prop) (w : V) : Gset U w ⊆ M w :=
  fun _ hx => (mem_Gset.1 hx).1

/-- If every pair `(x, w)` with `x ∈ G w` lies in `R`, then `Σ_w |G w| ≤ |R|`. (Stated for a
general `Fintype`, so that the elaborator never evaluates `Finset.univ` on `V`.) -/
theorem sum_card_le_of_pairs {α : Type*} [Fintype α] [DecidableEq α] (G : α → Finset α)
    (R : Finset (α × α)) (h : ∀ w, ∀ x ∈ G w, (x, w) ∈ R) : ∑ w, (G w).card ≤ R.card := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => (p.2, p.1)) (fun p hp => ?_) ?_
  · rw [Finset.mem_coe, Finset.mem_sigma] at hp
    exact h p.1 p.2 hp.2
  · rintro ⟨w, x⟩ _ ⟨w', x'⟩ _ hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    rfl

/-- The arcs counted by the sets `Gset U w` are distinct reversed arcs. -/
theorem sum_card_Gset_le (U : V → V → Prop) :
    ∑ w, (Gset U w).card ≤ (reversedArcs T U).card :=
  sum_card_le_of_pairs (Gset U) _ fun _ _ hx =>
    mem_reversedArcs.2 ⟨(mem_M.1 (mem_Gset.1 hx).1).2, (mem_Gset.1 hx).2⟩

/-- Every hole is covered by its `U`-dominator. -/
theorem holes_card_le_sum_cov (U : V → V → Prop) (hU : IsTournament U)
    (hS : HasSchutte 4 U) : holes.card ≤ ∑ w, cov w (Gset U w) := by
  calc holes.card
      ≤ (Finset.univ.biUnion fun w =>
          holes.filter fun H => w ∉ H ∧ need w H ⊆ Gset U w).card := by
        apply Finset.card_le_card
        intro H hH
        rw [Finset.mem_biUnion]
        obtain ⟨w, hw⟩ := hS H (isHole_of_mem_holes hH).1
        refine ⟨w, Finset.mem_univ _,
          Finset.mem_filter.2 ⟨hH, fun hwH => hU.irrefl w (hw w hwH), fun x hx => ?_⟩⟩
        exact mem_Gset.2 ⟨need_subset_M hH hx, hw x (Finset.mem_filter.1 hx).1⟩
    _ ≤ ∑ w, (holes.filter fun H => w ∉ H ∧ need w H ⊆ Gset U w).card :=
        Finset.card_biUnion_le
    _ = ∑ w, cov w (Gset U w) := rfl

/-! ## The knapsack step -/

theorem totalCost_map_pair {α : Type*} (c v : α → ℕ) (l : List α) :
    totalCost (l.map fun a => (c a, v a)) = (l.map c).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, totalCost, ih, List.sum_cons]

theorem totalCover_map_pair {α : Type*} (c v : α → ℕ) (l : List α) :
    totalCover (l.map fun a => (c a, v a)) = (l.map v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, totalCover, ih, List.sum_cons]

theorem tableA_entries : ∀ g, g < 16 → (g, tableA.getD g 0) ∈ tab := by decide +kernel

theorem tableB_entries : ∀ g, g < 16 → (g, tableB.getD g 0) ∈ tab := by decide +kernel

theorem mem_tab_of_le {g : ℕ} (hg : g ≤ 15) (w : V) : (g, (tabFor w).getD g 0) ∈ tab := by
  unfold tabFor
  split_ifs
  · exact tableA_entries g (by omega)
  · exact tableB_entries g (by omega)

/-- **Gain at least 16.** In a tournament with property `S_4` obtained from `T` by reversing
at most 20 arcs, some centre `w` has at least 16 reversed arcs `x → w` with `x ∈ M w`. -/
theorem exists_big_gain (U : V → V → Prop) (hU : IsTournament U) (hS : HasSchutte 4 U)
    (hR : (reversedArcs T U).card ≤ 20) : ∃ w, 16 ≤ (Gset U w).card := by
  by_contra hcon
  push Not at hcon
  set L : List Entry := (List.finRange 66).map fun w =>
    ((Gset U w).card, (tabFor w).getD (Gset U w).card 0) with hL
  have hmem : ∀ x ∈ L, x ∈ tab := by
    intro x hx
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    exact mem_tab_of_le (by have := hcon w; omega) w
  have hcost : totalCost L ≤ 20 := by
    rw [hL, totalCost_map_pair, ← Fin.sum_univ_def]
    exact (sum_card_Gset_le U).trans hR
  have hcover : 330 ≤ totalCover L := by
    rw [hL, totalCover_map_pair, ← Fin.sum_univ_def]
    calc 330 = holes.card := holes_card.symm
      _ ≤ ∑ w, cov w (Gset U w) := holes_card_le_sum_cov U hU hS
      _ ≤ ∑ w, (tabFor w).getD (Gset U w).card 0 := Finset.sum_le_sum fun w _ =>
          profile_bound w _ (Gset_subset_M U w) (by have := hcon w; omega)
  have := no_cover330_from_table L hmem hcost
  omega

end PaleyRepair
