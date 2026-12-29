import HasseGapBatch
import HasseProbeCount
import HasseProbeCuts

/-! A batch is indexed by absolute probe numbers. It can begin
after earlier batches have finished. Membership in the input gaps
rules out submitting a probe that has already been observed. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open Replay.Batch.Issued Probes
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def ranges (ps : List ℕ) := ps.map fun p => (lo p,hi p)
def schedule (ps : List ℕ) := ps.flatMap slices

variable {ps : List ℕ} {stop prior : ℕ} {xs : Ranges}

theorem distinct (nd : ps.Nodup) : (ranges ps).Nodup := by
  have inj : Function.Injective (fun p => (lo p,hi p)) := by
    intro p q eq
    have same : lo p = lo q := (Prod.mk.inj eq).1
    unfold lo at same
    exact Nat.mul_right_cancel (by decide : 0 < width*width)
      (Nat.add_left_cancel (Nat.add_right_cancel same))
  exact (List.nodup_map_iff inj).mpr nd

theorem inside (bound : ∀ p ∈ ps, p < 196) (i : ℕ) :
    Contains (ranges ps) i ↔ Contains (schedule ps) i := by
  constructor
  · rintro ⟨r,mem,hit⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨s,hs,low,high⟩ := (covers p i (bound p hp)).mpr hit
    exact ⟨s,List.mem_flatMap.mpr ⟨p,hp,hs⟩,low,high⟩
  · rintro ⟨s,hs,low,high⟩
    obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hs
    exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,(covers p i (bound p hp)).mp ⟨s,mem,low,high⟩⟩

theorem update (bound : ∀ p ∈ ps, p < 196) (nd : ps.Nodup)
    (old : count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (holes : ∀ p ∈ ps, (lo p,hi p) ∈ gaps stop xs) :
    count stop (xs ++ schedule ps) = some (prior + volume (ranges ps)) ∧
    gaps stop (xs ++ schedule ps) =
      (gaps stop xs).filter (fun r => !selectedGap (ranges ps) r) ∧
    (gaps stop (xs ++ schedule ps)).length + ps.length = (gaps stop xs).length := by
  have order := (gaps_exact old).1
  have sub : ∀ r ∈ ranges ps, r ∈ gaps stop xs := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact holes p hp
  have safe : ∀ r ∈ schedule ps, r.1 ≤ r.2 ∧ r.2 ≤ stop := by
    intro r hr
    obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have last : boundary p (Probes.parts p) ≤ stop :=
      (ends p (bound p hp)).2.le.trans (order.bounds (holes p hp)).2.2
    exact ⟨monotone p (Nat.le_succ j),
      (monotone p (Nat.succ_le_of_lt (List.mem_range.mp hj))).trans last⟩
  have now := fill_count old valid (distinct nd) sub safe (inside bound)
  have eq := fill_gaps old now sub (inside bound)
  refine ⟨now,eq,?_⟩
  have len : (ranges ps).length = ps.length := by rw [ranges,List.length_map]
  rw [eq,← len]
  apply filtered_length order (distinct nd) (selectedGap (ranges ps))
  intro r
  simp only [List.mem_filter,selectedGap,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨sub r h,h⟩⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
