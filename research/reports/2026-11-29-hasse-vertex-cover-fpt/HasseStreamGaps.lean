import HasseStreamWindows

/-! Normalize a possibly overlapping schedule, then check it and its
complement with independent cursors. Only endpoints, a count and a
word function are shared. Either schedule may be empty. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def completeRanges (I : Input) (a b stop : ℕ) (want : ℕ → ℕ) (xs : Issued.Ranges) :
    Option ℕ :=
  match Issued.count stop xs with
  | none => none
  | some n =>
    let holes := Issued.gaps stop xs
    if checkRanges I a b want (Issued.between stop holes) && checkRanges I b a want holes
    then some n else none

/-- The returned number credits only the original union. Success
requires the missing positions to pass their own checks as well. -/
theorem complete_ranges (I : Input) (a b stop n : ℕ) (want : ℕ → ℕ) (xs : Issued.Ranges) :
    completeRanges I a b stop want xs = some n ↔ Issued.count stop xs = some n ∧
      ∀ i < stop, (allCodes I)[i]? = some (want i) := by
  unfold completeRanges
  cases count : Issued.count stop xs with
  | none => simp
  | some m =>
    let holes := Issued.gaps stop xs
    obtain ⟨order,mem⟩ := Issued.gaps_exact count
    have kept := order.between_exact.2
    have both : (checkRanges I a b want (Issued.between stop holes) &&
        checkRanges I b a want holes) = true ↔
        ∀ i < stop, (allCodes I)[i]? = some (want i) := by
      rw [Bool.and_eq_true,check_ranges,check_ranges]
      constructor
      · rintro ⟨yes,no⟩ i lt
        by_cases hit : Issued.Contains holes i
        · exact no i hit
        · exact yes i ((kept i).mpr ⟨lt,hit⟩)
      · intro ok
        exact ⟨fun i h => ok i ((kept i).mp h).1,fun i h => ok i ((mem i).mp h).1⟩
    change (if (checkRanges I a b want (Issued.between stop holes) &&
      checkRanges I b a want holes) = true then some m else none) = some n ↔ _
    split
    · rename_i pass
      exact (and_iff_left (both.mp pass)).symm
    · rename_i miss
      exact iff_of_false (by simp) (fun h => miss (both.mpr h.2))

/-- A single whole-run stream and any valid decomposition into
independently checked intervals agree on every proposed word function,
including the transition into halt. -/
theorem complete_ranges_halt (I : Input) (a b n : ℕ) (want width : ℕ → ℕ)
    (xs : Issued.Ranges) :
    completeRanges I a b (pairedTicks I) want xs = some n ↔
      Issued.count (pairedTicks I) xs = some n ∧
        verify I a width want (pairedTicks I) = true := by
  rw [complete_ranges,verify_iff I a b width want (pairedTicks I),and_iff_right (rfl : pairedTicks I = pairedTicks I)]
  apply and_congr_right
  intro _
  constructor
  · intro ok i lt
    obtain ⟨x,hit,step,word⟩ := inspect_compiled I b i lt
    exact ⟨x,hit,step,Option.some.inj (word.symm.trans (ok i lt))⟩
  · intro ok i lt
    obtain ⟨x,hit,_,code⟩ := ok i lt
    obtain ⟨y,other,_,word⟩ := inspect_compiled I b i lt
    rw [← code,Option.some.inj (hit.symm.trans other),word]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
