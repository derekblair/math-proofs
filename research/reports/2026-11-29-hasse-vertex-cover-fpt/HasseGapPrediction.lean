import HassePacketRemainder
import HasseStreamGaps

/-! Retain an old predictor at the issued positions. Only in a gap
is it replaced by packet lookup. A wrong old prediction still fails,
even with a freshly checked stream covering every missing position. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def covers (i : ℕ) (r : Receipt) := decide (r.1.1 ≤ i ∧ i < r.1.2)

def predict (rows : List Receipt) (want : ℕ → ℕ) (i : ℕ) :=
  match rows.find? (covers i) with
  | none => want i
  | some r => (WidthPackets.readWord r.2 (i-r.1.1)).getD 0

variable {I : Input} {stop prior : ℕ} {xs : Issued.Ranges} {rows : List Receipt}

private theorem miss (eq : rows.map decode = xs.map (reference I))
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs) (i : ℕ) :
    rows.find? (covers i) = none ↔ ¬ Issued.Contains xs i := by
  have spans := (ordered eq 0 fits order).1
  rw [List.find?_eq_none,← spans]
  constructor
  · rintro absent ⟨r,mem,lo,hi⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    apply absent s hs
    unfold covers
    exact decide_eq_true ⟨lo,hi⟩
  · intro absent r hr hit
    have pair : r.1.1 ≤ i ∧ i < r.1.2 := of_decide_eq_true hit
    exact absent ⟨r.1,List.mem_map.mpr ⟨r,hr,rfl⟩,pair⟩

theorem correct (eq : rows.map decode = xs.map (reference I))
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs)
    (want : ℕ → ℕ) {i : ℕ} (hit : Issued.Contains xs i) :
    (allCodes I)[i]? = some (predict rows want i) := by
  unfold predict
  cases found : rows.find? (covers i) with
  | none => exact ((miss eq fits order i).mp found hit).elim
  | some r =>
    have pair : r.1.1 ≤ i ∧ i < r.1.2 := by
      simpa only [covers,decide_eq_true_eq] using List.find?_some found
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨x,atStep,_,word⟩ := (inspect eq fits order mem 0 (i-r.1.1)).2 (by omega)
    rw [Nat.add_sub_of_le pair.1] at atStep
    have span : r.1 ∈ xs := by
      rw [← (ordered eq 0 fits order).1]
      exact List.mem_map.mpr ⟨r,mem,rfl⟩
    have lt := (order.bounds span).2.2.trans fits
    obtain ⟨y,other,_,code⟩ := inspect_compiled I 0 i (pair.2.trans_le lt)
    rw [Option.some.inj (atStep.symm.trans other)] at word
    change (allCodes I)[i]? = some ((WidthPackets.readWord r.2 (i-r.1.1)).getD 0)
    rewrite [word,code]; rfl

theorem complete_iff (eq : rows.map decode = (Issued.gaps stop xs).map (reference I))
    (fits : stop ≤ pairedTicks I) (size : Issued.count stop xs = some prior)
    (a b : ℕ) (want : ℕ → ℕ) :
    Tandem.completeRanges I a b stop (predict rows want) xs = some prior ↔
      Tandem.credited I a b stop want xs = some prior := by
  obtain ⟨order,holes⟩ := Issued.gaps_exact size
  have keep (i : ℕ) (prev : Issued.Contains xs i) : predict rows want i = want i := by
    have outside : ¬ Issued.Contains (Issued.gaps stop xs) i :=
      fun hit => ((holes i).mp hit).2 prev
    rw [predict,(miss eq fits order i).mpr outside]
  have test : Tandem.credited I a b stop want xs = some prior ↔
      Tandem.checkRanges I a b want xs = true := by
    unfold Tandem.credited
    split <;> rename_i pass <;> simp [pass,size]
  rw [Tandem.complete_ranges,test,Tandem.check_ranges]
  constructor
  · rintro ⟨_,all⟩ i prev
    have early : i < stop := by
      obtain ⟨s,sub,_,mem⟩ := Issued.count_exact size
      exact Finset.mem_range.mp (sub ((mem i).mpr prev))
    rw [← keep i prev]
    exact all i early
  · intro old
    refine ⟨size,?_⟩
    intro i lt
    by_cases prev : Issued.Contains xs i
    · rw [keep i prev]
      exact old i prev
    · exact correct eq fits order want ((holes i).mpr ⟨lt,prev⟩)

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
