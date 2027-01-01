import MathProofs.Erdos151.RamseyBudgetRows
import MathProofs.Erdos151.RamseyLeafRowsData

/-! One search with an upper bound of twenty covers every possible
edge count between the four neighbors and the seventeen remaining
vertices. Split only the first mask and check each numbering once. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch
open Erdos151.MarkSums Erdos151.MarkSums.TripleBlocks

def LeafRecords (g : List ℕ) (cert : List Record) :=
  Between (survivors g 5 4 20 false) (Recorded g 22 leafLayouts cert) 0 0

theorem leaf_slice {g : List ℕ} {lo hi : ℕ} {cert : List Record}
    (valid : recordsValid g 22 leafLayouts cert = true)
    (ok : (budgetChunk g 5 3 20 false lo hi).all
      (fun xs => decide (xs ∈ cert.map Prod.fst)) = true) :
    Between (survivors g 5 4 20 false) (Recorded g 22 leafLayouts cert) lo hi := by
  intro ys m left right
  have hit : ys ∈ budgetChunk g 5 3 20 false lo hi := by
    unfold survivors at m
    obtain ⟨mem,pass⟩ := List.mem_filter.mp m
    change ys ∈ within (3+1) 20 ((choices g false).map (charged g 5 false)) at mem
    rw [within,List.mem_flatMap] at mem
    obtain ⟨a,i,tail⟩ := mem
    unfold budgetChunk
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,?_,tail⟩,pass⟩
    split at tail
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp tail
      exact List.mem_filter.mpr ⟨i,decide_eq_true ⟨left,right⟩⟩
    exact (List.not_mem_nil tail).elim
  exact recorded_of_mem (part := cert) (fun _ i => i) valid
    (of_decide_eq_true (List.all_eq_true.mp ok ys hit))

theorem LeafRecords.exact_cost {g : List ℕ} {cert : List Record} {t : ℕ}
    (p : LeafRecords g cert) (le : t ≤ 20) :
    coversCuts g 5 4 t 22 leafLayouts cert = true := by
  apply coversCuts_of_between
  intro xs m left right
  unfold completions candidates at m
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  have hit : xs ∈ survivors g 5 4 20 false := by
    change xs ∈ (within 4 20 ((allRows g).map (pick g 5))).filter (respects g 5)
    exact List.mem_filter.mpr ⟨within_of_exact a le,b⟩
  exact p xs hit left right

theorem number_leaf {A : SimpleGraph Point} {H : Finset Point} {x : Point}
    (h : Thin A H 6) (n : H.card = 22) (i : x ∈ H) (deg : (neighborsIn A H x).card = 4)
    {gs : Family} (known : ∃ g ∈ gs, ∃ f, Layout A (dual A H x) g f)
    (checked : ∀ g ∈ gs, ∃ cert, LeafRecords g cert) :
    ∃ g ∈ leafLayouts, ∃ f, Layout A H g f := by
  obtain ⟨g,j,f,r⟩ := known
  obtain ⟨cert,pass⟩ := checked g j
  have upper := h.rowsum_le x
  have lower : 4 ≤ rowsum A H x := by
    have one (w) (m : w ∈ neighborsIn A H x) : 1 ≤ (neighborsIn A H w).card := by
      rw [← h.row_size i m]
      omega
    have := sum_le_sum one
    rw [sum_const,smul_eq_mul,mul_one,deg] at this
    exact this
  have := h.mass_split i
  exact coversCuts_sound h i r
    (pass.exact_cost (t := rowsum A H x - 4) (by omega)) n deg (by omega)

end Erdos151.ActiveCuts.RowMasks.CutSearch
