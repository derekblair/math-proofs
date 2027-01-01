import HassePairedGaps

/-! Validate a coverage claim by executing the claimed positions.
Only the positions to omit enter the new pass. It starts at the
header and uses no stored action words or stack snapshots. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Reissue
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def ledger (I : Input) (depth stop : ℕ) (deferred : Issued.Ranges) :=
  replay I depth stop (Issued.between stop deferred)

theorem ledger_spec (I : Input) (depth stop : ℕ) (ds : Issued.Ranges)
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop ds) :
    let r := ledger I depth stop ds
    r.1.state.acc.steps = stop ∧
      spans r.2 = Issued.between stop ds ∧
      ∀ i z, Reads r.2 i z ↔ i < stop ∧ ¬ Issued.Contains ds i ∧
        (allCodes I)[i]? = some z := by
  obtain ⟨ready,mem⟩ := order.between_exact
  obtain ⟨time,out⟩ := replay_spec I depth stop _ fits ready
  dsimp only [ledger]
  rw [out]
  refine ⟨time,spans_slices I fits ready,?_⟩
  intro i z
  rw [reads_slices,mem,and_assoc]

/-- The claimed cardinality is also the number of distinct positions
with an action word in the new, individually issued ledger. -/
theorem ledger_count (I : Input) (depth : ℕ) {stop n : ℕ} {xs : Issued.Ranges}
    (fits : stop ≤ pairedTicks I) (ok : Issued.count stop xs = some n) :
    let r := ledger I depth stop (Issued.gaps stop xs)
    ∃ s : Finset ℕ, s ⊆ Finset.range stop ∧ s.card = n ∧
      ∀ i, i ∈ s ↔ ∃ z, Reads r.2 i z := by
  obtain ⟨s,sub,size,mem⟩ := Issued.count_exact ok
  obtain ⟨order,missing⟩ := Issued.gaps_exact ok
  have data := (ledger_spec I depth stop _ fits order).2.2
  refine ⟨s,sub,size,?_⟩
  intro i
  constructor
  · intro hi
    have lt := Finset.mem_range.mp (sub hi)
    have live : i < (allCodes I).length := by
      rw [(capture_all I).2]
      exact lt.trans_le fits
    refine ⟨(allCodes I)[i],(data i _).mpr ⟨lt,?_,List.getElem?_eq_getElem live⟩⟩
    exact fun h => ((missing i).mp h).2 ((mem i).mp hi)
  · rintro ⟨z,read⟩
    obtain ⟨lt,seen,_⟩ := (data i z).mp read
    apply (mem i).mpr
    by_contra miss
    exact seen ((missing i).mpr ⟨lt,miss⟩)

/-- Passes over the two complementary schedules give an exclusive,
exhaustive partition of actual observations, including both endpoints
of every compiled transition. No proposed windows have to be trusted. -/
theorem ledger_partition (I : Input) (depth other lookup stop : ℕ) (ds : Issued.Ranges)
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop ds) (i : ℕ) (lt : i < stop) :
    let a := ledger I depth stop ds
    let b := replay I other stop ds
    ∃ x, inspectAt I lookup i = some x ∧ CompiledAt I i x ∧
      (Reads a.2 i x.code ↔ ¬ Reads b.2 i x.code) ∧
      ∀ z, (Reads a.2 i z ∨ Reads b.2 i z) ↔ x.code = z := by
  obtain ⟨x,hit,step,word⟩ := inspect_compiled I lookup i (lt.trans_le fits)
  have data := (ledger_spec I depth stop ds fits order).2.2
  have out := (replay_spec I other stop ds fits order).2
  refine ⟨x,hit,step,?_,?_⟩
  · rw [data,out,reads_slices,word]
    simp [lt]
  · intro z
    rw [data,out,reads_slices,word,Option.some.injEq,and_iff_right lt]
    by_cases h : Issued.Contains ds i <;> simp [h]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Reissue
