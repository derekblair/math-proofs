import MathProofs.Erdos151.RamseySupport97

/-! A sufficient covering test for Copy67. On the five layouts it
suffices to cover the pairwise-compatible lists, before testing any
of the smaller independent sets. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97

def rejected : List ℕ :=
  [2759,35147,148629,536874,2168888,9175590,12779572,19923993]

set_option maxRecDepth 131072
set_option maxHeartbeats 800000000

theorem reject : respects graph2 7 rejected ≠ true := by
  have i : (17825792,2) ∈ allRows graph2 := by decide +kernel
  intro pass
  have no : ¬ (2 + (rejected.filter fun x => 17825792 &&& x == 0).length ≤ 8) := by decide
  exact no (of_decide_eq_true (List.all_eq_true.mp pass _ i))

def Pairs (g : List ℕ) :=
  within 8 54 ((choices g true).map (charged g 7 true))

def Covered (g : List ℕ) : Prop :=
  ∃ c ∈ catalogue, g = c.1 ∧
    ∀ xs ∈ Pairs g, xs ∈ c.2 ∨ (g = graph2 ∧ xs = rejected)

theorem Covered.support {g : List ℕ} (test : Covered g) :
    ∀ xs ∈ survivors g 7 8 54 true, Support g xs := by
  obtain ⟨c,i,rfl,hit⟩ := test
  intro xs j
  obtain ⟨k,pass⟩ := List.mem_filter.mp j
  rcases hit xs k with a|⟨e,rfl⟩
  · exact all_supported c i xs a
  rw [e] at pass
  exact (reject pass).elim

noncomputable section
open scoped Classical

/-- A 67-edge cut only needs a numbering by one of the five tables
and a cover of the pair lists on that table. -/
def Cover67 : Prop :=
  ∀ {lo hi : ℕ} {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph lo hi X) (v : Fin 34),
    (neighborsIn r.graph univ v).card = 8 → mass r.graph (dual r.graph univ v) = 134 →
      ∃ g f, Layout r.graph (dual r.graph univ v) g f ∧ Covered g

theorem from_cover (test : Cover67) {lo hi : ℕ} {X : Fin 34 → Finset (Fin 34)}
    (r : ResidualGraph lo hi X) (v : Fin 34)
    (cut : (neighborsIn r.graph univ v).card = 8 ∧ mass r.graph (dual r.graph univ v) = 134) :
    Contains34 X := by
  obtain ⟨_,_,layout,ok⟩ := test r v cut.1 cut.2
  exact of_layout r layout cut.1 ok.support

end
end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97
