import MathProofs.Erdos151.RamseyForcedRanges
import MathProofs.Erdos151.RamseyRecheck95

/-! Seven neighbors of a vertex leaving 25 positions. An optional
first test excludes a specified maximal row. A short list of
independent sets then suffices to refute every remaining packing. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

def trial66 (g : List ℕ) (r : ℕ) (tests : List (ℕ × ℕ)) :=
  let pool := ((choices g true).map (charged g 7 true)).filter fun x => permit r x.bits
  (within 7 44 pool).filter (passes tests 7)

theorem screened66 {g : List ℕ} (r : ℕ) (tests : List (ℕ × ℕ))
    (guard : r = 0 ∨ extraCheckAt 6 g r = true)
    (valid : validTests g tests = true) (empty : trial66 g r tests = []) : Recheck95 g := by
  intro xs mem
  have allowed (x) (i : x ∈ xs) : permit r x = true := by
    rcases guard with e|test
    · simp [permit,e]
    have ne : x ≠ r := by
      intro eq
      exact extra_absent_at (cap := 6) test mem (eq ▸ i)
    simp [permit,ne]
  unfold survivors at mem
  obtain ⟨part,ok⟩ := List.mem_filter.mp mem
  have hit : xs ∈ trial66 g r tests := by
    unfold trial66
    refine List.mem_filter.mpr ⟨thin_within part allowed,?_⟩
    unfold respects passes at ok
    unfold validTests at valid
    unfold passes
    apply List.all_eq_true.mpr
    intro z j
    exact List.all_eq_true.mp ok z (of_decide_eq_true (List.all_eq_true.mp valid z j))
  rw [empty] at hit
  exact (List.not_mem_nil hit).elim

end Erdos151.ActiveCuts.RowMasks.CutSearch
