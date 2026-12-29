import HasseOrderedSelection
import HasseProbeResume

/-! An ordered test on just the sample gaps can support any restart.
The accounting may use a later stopping time than the sample reader.
A grouped acceptance is a prediction of what the individual test
would return, not an assertion that a native job ran. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {rows kept : List GapPackets.Receipt} {cuts xs : Issued.Ranges}
  {stop prior limit m n : ℕ}

/-- Leave unrequested rows intact and obtain the test for any sublist.
The only computation involving packet words is on the small table. -/
theorem selection (eq : rows.map GapPackets.decode = cuts.map (GapPackets.reference I))
    (fits : limit ≤ pairedTicks I) (order : Issued.Spaced 0 limit cuts)
    (pass : GapPackets.removeOrdered 793 rows (ranges (segment m n)) = some kept) :
    kept.map GapPackets.decode =
      (cuts.filter (fun r => !Issued.selectedGap (ranges (segment m n)) r)).map
        (GapPackets.reference I) ∧
    ∀ k ≤ n, ∀ a b, ∀ r ∈ ranges (segment m k),
      r ∈ cuts ∧ Tandem.checkInterval I a b (fun _ => 793) r = true := by
  have unique : (rows.map Prod.fst).Nodup := by
    rw [(GapPackets.ordered eq 0 fits order).1]
    exact unique_ranges order
  obtain ⟨_,ok,rest⟩ := GapPackets.removeOrdered_spec unique pass
  refine ⟨by rw [rest,GapPackets.without_eq eq],?_⟩
  intro k hk a b r hr
  apply (GapPackets.confirms_iff eq fits order 793 a b _).mp ok r
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have lt := List.mem_range.mp hj
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩,rfl⟩

/-- Given one successful ordered selection, the only link required to
the global ledger is inclusion of the sample gaps. An earlier failed
prediction cannot be hidden by a later successful check. -/
theorem resume (eq : rows.map GapPackets.decode = cuts.map (GapPackets.reference I))
    (fits : limit ≤ pairedTicks I) (order : Issued.Spaced 0 limit cuts)
    (pass : GapPackets.removeOrdered 793 rows (ranges (segment m n)) = some kept)
    (last : n ≤ 147) (old : Issued.count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (sub : ∀ r ∈ cuts, r ∈ Issued.gaps stop xs)
    (k : ℕ) (lo : m ≤ k) (hi : k ≤ n) :
    let ps := segment m k
    let next := xs ++ schedule ps
    let total := prior + Issued.volume (ranges ps)
    Issued.count stop next = some total ∧
    (Issued.gaps stop next).length + (k-m) = (Issued.gaps stop xs).length ∧
    Issued.gaps stop next =
      (Issued.gaps stop xs).filter (fun r => !Issued.selectedGap (ranges ps) r) ∧
    ∀ a b want, Tandem.credited I a b stop (extend ps want) next = some total ↔
      Tandem.credited I a b stop want xs = some prior := by
  intro ps next total
  obtain ⟨len,nd,props,_,_⟩ := segment_spec lo (hi.trans last)
  have bound : ∀ p ∈ ps, p < 196 := fun p hp => (props p hp).2.1
  have selected := (selection eq fits order pass).2 k hi
  have test (a b : ℕ) (r : ℕ × ℕ) (hr : r ∈ ranges ps) :=
    And.intro (sub r (selected a b r hr).1) (selected a b r hr).2
  obtain ⟨now,rest,size⟩ := update bound nd old valid (fun p hp =>
    (test 0 0 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)).1)
  refine ⟨now,?_,rest,?_⟩
  · rw [← len]
    exact size
  · intro a b want
    unfold next total Tandem.credited
    rw [Bool.eq_iff_iff.mpr (extend_test bound a b old (test a b) want),now,old]
    by_cases h : Tandem.checkRanges I a b want xs = true <;> simp [h]

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
