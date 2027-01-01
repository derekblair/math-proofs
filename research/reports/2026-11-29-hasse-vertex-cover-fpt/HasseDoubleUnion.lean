import HasseDoubleCoverage
import HasseIssuedBounds

/-! Add an arbitrary prefix of the 350 slices to the earlier windows.
A single gap shrinks from the left and disappears at the last slice.
The count covers everything from the header to the width exit. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Doubling
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def windows (n : ℕ) := Cube.windows ++ Tandem.adjacent cut n

private theorem valid {n : ℕ} (le : n ≤ 350) :
    ∀ r ∈ windows n, r.1 ≤ r.2 ∧ r.2 ≤ stop := by
  intro r mem
  unfold windows Tandem.adjacent at mem
  rcases List.mem_append.mp mem with old | more
  · simp only [Cube.windows,List.mem_cons,List.not_mem_nil,or_false] at old
    rcases old with rfl | rfl | rfl | rfl <;> decide +kernel
  · obtain ⟨j,hit,rfl⟩ := List.mem_map.mp more
    have bound : j + 1 ≤ 350 := (Nat.succ_le_of_lt (List.mem_range.mp hit)).trans le
    exact ⟨increasing.monotone (Nat.le_succ j),
      (increasing.monotone bound).trans endpoints.2.2.2.2.1⟩

private theorem outside (n i : ℕ) :
    i < stop ∧ ¬ Issued.Contains (windows n) i ↔ cut n ≤ i ∧ i < cut 350 := by
  have count : Issued.count stop Cube.windows = some 582451004713422 := Cube.residual.1
  have gap : Issued.gaps stop Cube.windows = [(cut 0,cut 350)] := by
    rw [endpoints.1,endpoints.2.1]
    exact Cube.residual.2
  have previous : i < stop ∧ ¬ Issued.Contains Cube.windows i ↔ cut 0 ≤ i ∧ i < cut 350 := by
    rw [← (Issued.gaps_exact count).2 i,gap,Issued.contains_cons]
    simp [Issued.Contains]
  rw [windows,Issued.contains_append,coverage,not_or,← and_assoc,previous]
  have first := increasing.monotone (Nat.zero_le n)
  omega

theorem prefix_count (n : ℕ) (le : n ≤ 350) :
    Issued.count stop (windows n) = some (stop - (cut 350 - cut n)) ∧
      ∀ i, Issued.Contains (Issued.gaps stop (windows n)) i ↔ cut n ≤ i ∧ i < cut 350 :=
  Issued.count_without (valid le) (outside n)

theorem closed :
    Issued.count stop (windows 350) = some stop ∧ Issued.gaps stop (windows 350) = [] := by
  have total : Issued.count stop (windows 350) = some stop := by
    simpa only [Nat.sub_self,Nat.sub_zero] using (prefix_count 350 le_rfl).1
  exact ⟨total,Issued.gaps_none total⟩

/-- Form an index only up to the start of width construction. For
the entire width stage, use the twelve supplied packets instead. -/
def want (depth : ℕ) : ℕ → ℕ :=
  let pre := strictSlice pairedCode pairedMatch depth (widthBoundary 0) (origin (Points.antichain 0))
  fun i => if i < widthBoundary 0 then (WidthPackets.readWord pre i).getD 0 else Cube.want i

theorem prediction (depth i : ℕ) (lt : i < stop) :
    (allCodes (Points.antichain 0))[i]? = some (want depth i) := by
  dsimp only [want]
  by_cases early : i < widthBoundary 0
  · let I := Points.antichain 0
    obtain ⟨_,_,_,_,words⟩ := (aligned_start I).strictSlice pairedMatch depth (widthBoundary 0)
    have start : unread pairedCode (pairedLog I) (origin I) = allCodes I := by
      rewrite [unread,show (origin I).acc.steps = 0 from rfl,List.drop_zero]; rfl
    have limit : widthBoundary 0 ≤ 54806021878359603266699481585837885 := by decide +kernel
    obtain ⟨x,_,_,hit⟩ := empty_compiled depth i (early.trans_le limit)
    rw [ite_eq_left early,WidthPackets.readWord_eq,words,start,List.getElem?_take_of_lt early]
    change (allCodes I)[i]? = some ((allCodes I)[i]?.getD 0)
    rewrite [hit]; rfl
  · rw [ite_eq_right early]
    exact predicted i (not_lt.mp early) lt

/-- This is the result if Lean checks the individual steps. It does
not supply evidence that an external checker ran any given slice. -/
theorem credited (a b depth n : ℕ) (le : n ≤ 350) :
    Tandem.credited (Points.antichain 0) a b stop (want depth) (windows n) =
      some (stop - (cut 350 - cut n)) := by
  have count := (prefix_count n le).1
  obtain ⟨s,sub,_,mem⟩ := Issued.count_exact count
  have pass : Tandem.checkRanges (Points.antichain 0) a b (want depth) (windows n) = true := by
    rw [Tandem.check_ranges]
    intro i h
    exact prediction depth i (Finset.mem_range.mp (sub ((mem i).mpr h)))
  rw [Tandem.credited,ite_eq_left pass,count]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Doubling
