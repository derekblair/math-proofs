import MathProofs.Erdos151.RamseyNarrow97

/-! Join separately checked layouts without evaluating the pair search
on the whole catalogue. Each layout occurs only once in the catalogue. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem distinct : ∀ a ∈ catalogue, ∀ b ∈ catalogue, a.1 = b.1 → a.2 = b.2 :=
  by decide +kernel

theorem positive_of_four (zero : Covered graph0) (one : Covered graph1)
    (two : Covered graph2) (three : Covered graph3) (four : Covered graph4) :
    catalogue.all listed = true := by
  apply List.all_eq_true.mpr
  intro c i
  have cov : Covered c.1 := by
    simp only [catalogue,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl|rfl|rfl
    · exact zero
    · exact one
    · exact two
    · exact three
    exact four
  obtain ⟨k,j,e,all⟩ := cov
  apply List.all_eq_true.mpr
  intro xs u
  apply decide_eq_true
  rw [distinct c i k j e]
  exact all xs u

theorem cover_of_four {outside : Family}
    (floor : Floor (Fin 34) 8 34 129)
    (known : Known (Fin 34) 7 25 67 (outside ++ catalogue.map Prod.fst))
    (negative : outside.all other = true)
    (zero : Covered graph0) (one : Covered graph1)
    (two : Covered graph2) (three : Covered graph3) (four : Covered graph4) : Cover67 :=
  cover_of_tests floor known negative (positive_of_four zero one two three four)

end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97
