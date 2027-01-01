import HasseFinalActions
import HasseGapPrediction

/-! Replace the selected packets by direct digit predictions.
Elsewhere the retained packets and old prediction give exactly
the same answers, including on erroneous earlier submissions. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.FinalScan
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def covers (i k : ℕ) := decide (lo k ≤ i ∧ i < hi k)

def lookup (n : ℕ) (kept : List GapPackets.Receipt) (want : ℕ → ℕ) (i : ℕ) :=
  match (List.range n).find? (covers i) with
  | none => GapPackets.predict kept want i
  | some k => if digit k i then 923 else 793

variable {I : Input} {stop n prior : ℕ} {xs : Issued.Ranges} {rows : List GapPackets.Receipt}

private theorem outside (i : ℕ) (miss : (List.range n).find? (covers i) = none)
    (rs : List GapPackets.Receipt) :
    (GapPackets.without (whole n) rs).find? (GapPackets.covers i) =
      rs.find? (GapPackets.covers i) := by
  have absent := List.find?_eq_none.mp miss
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases mem : r.1 ∈ whole n
    · have skip : ¬ GapPackets.covers i r = true := by
        obtain ⟨k,hk,eq⟩ := List.mem_map.mp mem
        rw [GapPackets.covers,← eq]
        exact absent k hk
      have dropHead : GapPackets.without (whole n) (r :: rs) = GapPackets.without (whole n) rs := by
        simp [GapPackets.without,Issued.selectedGap,mem]
      rw [dropHead,List.find?_cons_of_neg skip]
      exact ih
    · have keep : GapPackets.without (whole n) (r :: rs) = r :: GapPackets.without (whole n) rs := by
        simp [GapPackets.without,Issued.selectedGap,mem]
      rw [keep,List.find?_cons,List.find?_cons,ih]

/-- Agreement on all clocks, including unissued gaps, previously
observed intervals, and positions outside the measured prefix. -/
theorem lookup_eq (eq : rows.map GapPackets.decode = xs.map (GapPackets.reference I))
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs)
    (le : n ≤ 4) (ok : accepts n rows = true) (want : ℕ → ℕ) :
    lookup n (GapPackets.without (whole n) rows) want = GapPackets.predict rows want := by
  funext i
  unfold lookup
  cases found : (List.range n).find? (covers i) with
  | none => rw [GapPackets.predict,outside i found,GapPackets.predict]
  | some k =>
    have span : lo k ≤ i ∧ i < hi k := by
      simpa only [covers,decide_eq_true_eq] using List.find?_some found
    have lt := List.mem_range.mp (List.mem_of_find?_eq_some found)
    obtain ⟨mem,test⟩ := accepted eq le ok k lt 0 0
    have word := (Tandem.check_interval I 0 0 _ _ _).mp test i span.1 span.2
    rw [prediction k i span.2] at word
    have hit : Issued.Contains xs i := ⟨_,mem,span⟩
    exact Option.some.inj (word.symm.trans (GapPackets.correct eq fits order want hit))

/-- Acceptance of the selected runs leaves exactly the old test.
This equivalence does not assert that the old predictions passed. -/
theorem completion (eq : rows.map GapPackets.decode = (Issued.gaps stop xs).map (GapPackets.reference I))
    (fits : stop ≤ pairedTicks I) (old : Issued.count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (le : n ≤ 4) (ok : accepts n rows = true) (a b : ℕ) (want : ℕ → ℕ) :
    Tandem.completeRanges I a b stop (lookup n (GapPackets.without (whole n) rows) want)
        (xs ++ submitted n) = some (prior + Issued.volume (whole n)) ↔
      Tandem.credited I a b stop want xs = some prior := by
  have now := (retain eq fits old valid le ok).1
  rw [lookup_eq eq fits (Issued.gaps_exact old).1 le ok,
    ← GapPackets.complete_iff eq fits old a b want,
    Tandem.complete_ranges,Tandem.complete_ranges]
  exact ⟨fun h => ⟨old,h.2⟩,fun h => ⟨now,h.2⟩⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.FinalScan
