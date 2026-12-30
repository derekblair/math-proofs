import MathProofs.Erdos151.RamseySpanning97
import MathProofs.Erdos151.RamseyPositive97

/-! Eight certificates for enlarged rows on the five layouts of §758.
These proofs do not require deciding which optional edges are present. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97

set_option maxRecDepth 131072
set_option maxHeartbeats 800000000
set_option Elab.async false

theorem support0_0 : Support graph0 rows0_0 := by
  refine ⟨fixed0_0,order0_0,rfl,?_,?_⟩
  · decide +kernel
  decide +kernel

theorem support0_1 : Support graph0 rows0_1 := by
  refine ⟨fixed0_1,order0_1,rfl,?_,?_⟩
  · decide +kernel
  decide +kernel

theorem support0_2 : Support graph0 rows0_2 := by
  refine ⟨fixed0_2,order0_2,rfl,?_,?_⟩
  · decide +kernel
  decide +kernel

theorem support0_3 : Support graph0 rows0_3 := by
  refine ⟨fixed0_3,order0_3,rfl,?_,?_⟩
  · decide +kernel
  decide +kernel

theorem support1_0 : Support graph1 rows1_0 := by
  refine ⟨fixed1_0,order1_0,rfl,?_,?_⟩
  · decide +kernel
  decide +kernel

theorem support2_0 : Support graph2 rows2_0 := by
  refine ⟨fixed2_0,order2_0,rfl,?_,?_⟩
  · decide +kernel
  decide +kernel

theorem support3_0 : Support graph3 rows3_0 := by
  refine ⟨fixed3_0,order3_0,rfl,?_,?_⟩
  · decide +kernel
  decide +kernel

theorem support4_0 : Support graph4 rows4_0 := by
  refine ⟨fixed4_0,order4_0,rfl,?_,?_⟩
  · decide +kernel
  decide +kernel

def catalogue : List (List ℕ × List (List ℕ)) :=
  [(graph0,lists0),(graph1,lists1),(graph2,lists2),(graph3,lists3),(graph4,lists4)]

theorem all_supported : ∀ c ∈ catalogue, ∀ xs ∈ c.2, Support c.1 xs := by
  intro c i xs j
  simp only [catalogue,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl
  · simp only [lists0,List.mem_cons,List.not_mem_nil,or_false] at j
    rcases j with rfl|rfl|rfl|rfl
    · exact support0_0
    · exact support0_1
    · exact support0_2
    exact support0_3
  · rw [lists1,List.mem_singleton] at j
    exact j.symm ▸ support1_0
  · rw [lists2,List.mem_singleton] at j
    exact j.symm ▸ support2_0
  · rw [lists3,List.mem_singleton] at j
    exact j.symm ▸ support3_0
  · rw [lists4,List.mem_singleton] at j
    exact j.symm ▸ support4_0

end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97
