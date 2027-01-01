import MathProofs.Erdos151.RamseyForcedRanges

/-! In the six-row test a row meeting all independent sixes can
still be impossible. Check the other five rows against its missed
fives, then omit the excluded mask from the compatibility search. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

def guardedSix (g : List ℕ) (r t lo hi : ℕ) :=
  let pool := ((choices g true).map (charged g 6 true)).filter fun x => permit r x.bits
  (scanIntervals 6 t pool [(lo,hi)]).filter (respects g 6)

theorem empty_guarded_six {g : List ℕ} {r t lo hi : ℕ}
    (guard : extraCheckFor 5 5 g r = true)
    (ok : guardedSix g r t lo hi = []) :
    Between (survivors g 6 6 t true) (fun _ => False) lo hi := by
  intro ys m l h
  have allowed (x) (i : x ∈ ys) : permit r x = true := by
    have ne : x ≠ r := fun eq => extra_absent_for (d := 5) (cap := 5) guard m (eq ▸ i)
    simp [permit,ne]
  unfold survivors at m
  obtain ⟨orig,pass⟩ := List.mem_filter.mp m
  suffices hit : ys ∈ guardedSix g r t lo hi by
    rw [ok] at hit
    exact List.not_mem_nil hit
  unfold guardedSix
  exact List.mem_filter.mpr ⟨scan_mem (thin_within orig allowed) ⟨l,h,trivial⟩,pass⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch
