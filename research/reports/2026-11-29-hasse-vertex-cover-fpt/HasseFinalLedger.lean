import HasseFinalProbes
import HassePacketInterior
import HasseProbeCount

/-! The suffix and 56 slices together fill exactly one old gap.
Check the requested intervals in the packet collection before
filtering. The two-term run cannot supply these intervals. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.FinalScan
open HasseVertexCoverFPT (Input)
open Replay.Batch Replay.Batch.Issued
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def whole (n : ℕ) := (List.range n).map fun k => (lo k,hi k)
def splitAtProbe (k : ℕ) := (pivot k,hi k) :: slices k
def submitted (n : ℕ) := (List.range n).flatMap splitAtProbe
def accepts (n : ℕ) (rows : List GapPackets.Receipt) :=
  (List.range n).all fun k => GapPackets.matchesRuns rows (lo k,hi k) (expected k)

theorem volumes :
    volume (whole 1) = 407724930100735 ∧
    volume (whole 2) = 1397870108775843 ∧
    volume (whole 3) = 2970435536025324 ∧
    volume (whole 4) = 5125421211849177 := by
  decide +kernel

private theorem cover (k i : ℕ) (lt : k < 4) :
    Contains (splitAtProbe k) i ↔ lo k ≤ i ∧ i < hi k := by
  obtain ⟨pos,le,_,_,first,last⟩ := bounds k lt
  rw [splitAtProbe,contains_cons,slices,Tandem.adjacent_iff (monotone k),first,last]
  omega

theorem same_set {n : ℕ} (le : n ≤ 4) (i : ℕ) :
    Contains (whole n) i ↔ Contains (submitted n) i := by
  constructor
  · rintro ⟨r,mem,hit⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    obtain ⟨s,hs,inside⟩ := (cover k i ((List.mem_range.mp hk).trans_le le)).mpr hit
    exact ⟨s,List.mem_flatMap.mpr ⟨k,hk,hs⟩,inside⟩
  · rintro ⟨s,mem,hit⟩
    obtain ⟨k,hk,hs⟩ := List.mem_flatMap.mp mem
    exact ⟨_,List.mem_map.mpr ⟨k,hk,rfl⟩,
      (cover k i ((List.mem_range.mp hk).trans_le le)).mp ⟨s,hs,hit⟩⟩

variable {I : Input} {stop prior n : ℕ} {xs : Ranges} {rows : List GapPackets.Receipt}

theorem accepted (eq : rows.map GapPackets.decode = xs.map (GapPackets.reference I))
    (le : n ≤ 4) (ok : accepts n rows = true) (k : ℕ) (lt : k < n) (d e : ℕ) :
    (lo k,hi k) ∈ xs ∧
    Tandem.checkInterval I d e (Interior.predictSplit (pivot k) 793 (suffix k))
      (lo k,hi k) = true := by
  have test := List.all_eq_true.mp ok k (List.mem_range.mpr lt)
  obtain ⟨pos,upper,_⟩ := bounds k (lt.trans_le le)
  refine ⟨(GapPackets.matched eq test).1,?_⟩
  exact GapPackets.mixed_check eq test ⟨pos.le,upper⟩
    (by rw [suffix,List.length_map,List.length_range]) d e

/-- An accepted selection in a collection on the old complement.
The new count refers to the union. The order assertion is about all
surviving words, at an independent replay depth. -/
theorem retain (eq : rows.map GapPackets.decode = (gaps stop xs).map (GapPackets.reference I))
    (fits : stop ≤ pairedTicks I) (old : Issued.count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (le : n ≤ 4) (ok : accepts n rows = true) :
    let next := xs ++ submitted n
    let kept := GapPackets.without (whole n) rows
    Issued.count stop next = some (prior + volume (whole n)) ∧
    (gaps stop next).length + n = (gaps stop xs).length ∧
    kept.map Prod.fst = gaps stop next ∧
    ∀ d, kept.map GapPackets.block = (Reissue.replay I d stop (gaps stop next)).2 := by
  intro next kept
  have order := (gaps_exact old).1
  have nd : (whole n).Nodup := by interval_cases n <;> decide +kernel
  have sub : ∀ r ∈ whole n, r ∈ gaps stop xs := by
    intro r mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    exact (accepted eq le ok k (List.mem_range.mp hk) 0 0).1
  have safe : ∀ r ∈ submitted n, r.1 ≤ r.2 ∧ r.2 ≤ stop := by
    intro r mem
    obtain ⟨k,hk,hr⟩ := List.mem_flatMap.mp mem
    have last := (order.bounds (sub _ (List.mem_map.mpr ⟨k,hk,rfl⟩))).2.2
    obtain ⟨_,mid,_,_,_,finish⟩ := bounds k ((List.mem_range.mp hk).trans_le le)
    rcases List.mem_cons.mp hr with rfl | slice
    · exact ⟨mid,last⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp slice
      have up := monotone k (Nat.succ_le_of_lt (List.mem_range.mp hj))
      exact ⟨monotone k (Nat.le_succ j),up.trans (finish.le.trans (mid.trans last))⟩
  have now := fill_count old valid nd sub safe (same_set le)
  have rem := fill_gaps old now sub (same_set le)
  have decoded : kept.map GapPackets.decode = (gaps stop next).map (GapPackets.reference I) := by
    unfold next
    rw [rem]
    exact GapPackets.without_eq eq (whole n)
  have replay (d : ℕ) := GapPackets.ordered decoded d fits (gaps_exact now).1
  refine ⟨now,?_,(replay 0).1,fun d => (replay d).2⟩
  unfold next
  rw [rem]
  have len := filtered_length order nd (selectedGap (whole n)) (by
    intro r
    simp only [List.mem_filter,selectedGap,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨sub r h,h⟩⟩)
  rwa [show (whole n).length = n by rw [whole,List.length_map,List.length_range]] at len

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.FinalScan
