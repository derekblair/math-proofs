import HasseSplitInterior
import HassePacketSelection

/-! Select a whole interval with a prescribed run list from the
strict packet collection. Require the exact endpoints as well as
the words. No enumeration of the absolute clocks enters the test. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def matchesRuns (rows : List Receipt) (r : ℕ × ℕ) (rs : Interior.Runs) : Bool :=
  rows.any fun x => decide (x.1 = r) && decide (Interior.singleRows x.2 = some rs)

variable {I : Input} {xs : Issued.Ranges} {rows : List Receipt}
  {lo hi cut z : ℕ} {tail : List ℕ}

theorem matched {rs : Interior.Runs} (eq : rows.map decode = xs.map (reference I))
    (ok : matchesRuns rows (lo,hi) rs = true) :
    (lo,hi) ∈ xs ∧ Interior.unpack rs = ((allCodes I).drop lo).take (hi-lo) := by
  obtain ⟨x,mem,pass⟩ := List.any_eq_true.mp ok
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at pass
  have hit : decode x ∈ xs.map (reference I) := by
    rw [← eq]
    exact List.mem_map.mpr ⟨x,mem,rfl⟩
  obtain ⟨r,hr,same⟩ := List.mem_map.mp hit
  have span : r = (lo,hi) := (congrArg Prod.fst same).trans pass.1
  subst r
  exact ⟨hr,(Interior.singleRows_spec pass.2).trans (congrArg Prod.snd same).symm⟩

/-- Inspect either side of the split. The prediction to the right
can be nonconstant, including a first word equal to the prefix. -/
theorem mixed_check (eq : rows.map decode = xs.map (reference I))
    (ok : matchesRuns rows (lo,hi) (Interior.mixed (cut-lo) z tail) = true)
    (mid : lo ≤ cut ∧ cut ≤ hi) (size : tail.length = hi-cut) (d e : ℕ) :
    Tandem.checkInterval I d e (Interior.predictSplit cut z tail) (lo,hi) = true := by
  have words := (matched eq ok).2
  rw [Interior.mixed_words] at words
  rw [Tandem.check_interval]
  intro i left right
  have word : (List.replicate (cut-lo) z ++ tail)[i-lo]? =
      (((allCodes I).drop lo).take (hi-lo))[i-lo]? := congrArg (fun ws => ws[i-lo]?) words
  rw [List.getElem?_take_of_lt (show i-lo < hi-lo by omega),
    List.getElem?_drop,Nat.add_sub_of_le left] at word
  rw [← word]
  exact Interior.split_word mid.1 size left right

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
