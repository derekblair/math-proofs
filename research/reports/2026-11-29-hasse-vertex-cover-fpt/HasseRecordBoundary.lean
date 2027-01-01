import HassePackedRecords
import HasseRecordResume
import HassePairedLog

/-! An absolute index in the original log. The arithmetic address
does not evaluate either the log or the point solver clock. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def recordBoundary (n : ℕ) :=
  antichainInterpolation n -
    Lagrange.positiveTicks (n+49) (Reader.pairWidth 0 n) (Points.interpWidth n) +
    entryDistance n

private theorem boundary_cost (I : Input) (h : (Exec.core I).length = 0)
    (d : Cut) (valid : Valid I d) :
    recordBoundary I.n = recordDuration I d + entryDistance I.n := by
  have time := literalCost_split I d valid
  rw [literalCost_eq (empty_clock I h) valid, zero_interpolation I h, antichain_interpolation,
    suffixTicks, reconstructionTicks, h, Reader.zero_node_count] at time
  rw [recordBoundary, time]
  exact congrArg (· + entryDistance I.n) (Nat.add_sub_cancel _ _)

/-- The label is the first width fork of the original reconstruction.
The prefix contains the header, the sole grid, and all the point calls. -/
theorem record_boundary (I : Input) (h : (Exec.core I).length = 0) :
    Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
      (some pairedSite.right.right.beginAt) (Packed.unpack (packedRecords I))
      (recordBoundary I.n) := by
  let d : Cut := ⟨0,0,0⟩
  have mem : d.index ∈ Loop.indices I := by rw [zero_indices I h]; exact List.mem_cons_self
  rw [Loop.indices, List.mem_filter, List.mem_range] at mem
  have valid : Valid I d := mem
  have run := production_exact I d valid
  rw [← recordDuration_eq I d valid] at run
  have body := first_two (p := Layout.gridOf layout) (q := mounted prepare pairedSample)
    (r := reconstruct) pairedSite run
  rw [packed_records I h, boundary_cost I h d valid]
  exact (first_entry I h).append body

/-- This is the same edge as in the full, unbounded, single-step walk. -/
theorem first_record_edge (I : Input) (h : (Exec.core I).length = 0) :
    (pairedLog I)[recordBoundary I.n]? =
      some (Packed.edge pairedCode pairedSite.right.right.beginAt (packedRecords I)) :=
  Packed.log_edge (paired_log I).1 (record_boundary I h)

end HasseCounting.Stack.SampleSweep.Segment
