import HasseDivisionUnion
import HasseDivisionSurvey

/-! Relate the combined prediction test to the old test and the
grouped bins, in both directions. The premises specify which gaps
are selected and which word is requested there. They do not assert
that either test has been run. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
open Replay.Batch.Issued
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : HasseVertexCoverFPT.Input} {stop prior n : ℕ} {xs : Ranges} {keys : List ℕ}

private theorem credit_iff (a b : ℕ) (want : ℕ → ℕ) (size : count stop xs = some prior) :
    Tandem.credited I a b stop want xs = some prior ↔
      ∀ i, Contains xs i → (allCodes I)[i]? = some (want i) := by
  rw [← Tandem.check_ranges I a b want xs,Tandem.credited,size]
  split <;> rename_i h <;> simp [h]

/-- One survey suffices. Its depth need not match either cursor of
the position-by-position check. Overlaps inside the old schedule
continue to count only once. -/
theorem combined_iff (le : n ≤ 49) (key : 793 ∈ keys) (depth a b : ℕ)
    (fits : stop ≤ pairedTicks I) (size : count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (holes : ∀ k < n, (left k,right k) ∈ gaps stop xs)
    (want : ℕ → ℕ) (predict : ∀ i, Contains (windows n) i → want i = 793) :
    Tandem.credited I a b stop want (xs ++ windows n) = some (prior+total n) ↔
      Tandem.credited I a b stop want xs = some prior ∧
      ∀ k < n, ∃ row, ((left k,right k),row) ∈
        (GapFrequency.survey I keys depth stop (gaps stop xs)).2 ∧ (793,right k-left k) ∈ row := by
  rw [credit_iff a b want (gain le size valid holes),credit_iff a b want size]
  have bin (k : ℕ) (lt : k < n) :=
    GapFrequency.constant_iff key depth a b fits (gaps_exact size).1 (holes k lt)
  constructor
  · intro good
    refine ⟨fun i hit => good i ((contains_append _ _ i).mpr (.inl hit)),?_⟩
    intro k lt
    apply (bin k lt).mpr
    rw [Tandem.check_interval]
    intro i lo hi
    have more : Contains (windows n) i := (inside le).mpr ⟨k,lt,lo,hi⟩
    exact (good i ((contains_append _ _ i).mpr (.inr more))).trans (congrArg some (predict i more))
  · rintro ⟨old,bins⟩ i hit
    rcases (contains_append _ _ i).mp hit with prev | more
    · exact old i prev
    · rw [predict i more]
      obtain ⟨k,lt,lo,hi⟩ := (inside le).mp more
      have test := (bin k lt).mp (bins k lt)
      rw [Tandem.check_interval] at test
      exact test i lo hi

/-- Schedule arithmetic only, before any claim of observation. -/
theorem thirty_sizes :
    total 30 = 12231747904354215 ∧ total 30 - total 24 = 2446349580880545 ∧
    total 49 - total 30 = 7746773672802939 ∧
    10774942933272340 + total 30 = 23006690837626555 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
