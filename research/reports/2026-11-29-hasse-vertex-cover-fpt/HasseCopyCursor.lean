import HasseRestoreWindow

/-! Decode every edge in the first width copy directly. Each source
uses a complete packed memory. Both the empty fork and empty restore
are included, and no prefix of either loop is scanned by the decoder. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def copyPoint (I : Input) (j : ℕ) : Label pairedBody.Lbl × Packed.Memory Bus :=
  let W := Reader.pairWidth 0 I.n
  if j ≤ W then (pairedSite.right.right.beginAt, forkMemory I j)
  else (restoreLabel, restoreMemory I (j-(W+1)))

theorem copy_trace (I : Input) (h : (Exec.core I).length = 0)
    (j : ℕ) (lt : j < 2 * Reader.pairWidth 0 I.n + 2) :
    Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
      (some (copyPoint I j).1) (Packed.unpack (copyPoint I j).2) (recordBoundary I.n + j) := by
  dsimp only [copyPoint]
  split
  · exact fork_trace I h j (by assumption)
  · have tr := restore_trace I h (j-(Reader.pairWidth 0 I.n+1)) (by omega)
    rw [restoreBoundary, show recordBoundary I.n + Reader.pairWidth 0 I.n + 1 +
      (j-(Reader.pairWidth 0 I.n+1)) = recordBoundary I.n+j by omega] at tr
    exact tr

theorem copy_edge (I : Input) (h : (Exec.core I).length = 0)
    (j : ℕ) (lt : j < 2 * Reader.pairWidth 0 I.n + 2) :
    (pairedLog I)[recordBoundary I.n+j]? =
      some (Packed.edge pairedCode (copyPoint I j).1 (copyPoint I j).2) :=
  Packed.log_edge (paired_log I).1 (copy_trace I h j lt)

/-- Once the copy ends, resume from its final empty test. Thus the
next copy consumer (drop qw) is also accessible in one instruction. -/
def copyCursor (I : Input) (j : ℕ) : Cursor :=
  let i := min j (2 * Reader.pairWidth 0 I.n + 1)
  let r := copyPoint I i
  Packed.advance pairedCode (j-i) (some r.1) r.2

theorem copy_cursor (I : Input) (h : (Exec.core I).length = 0) (j : ℕ) :
    Located I (recordBoundary I.n+j) (copyCursor I j) := by
  let i := min j (2 * Reader.pairWidth 0 I.n + 1)
  have le : i ≤ j := min_le_left _ _
  have front := copy_trace I h i (Nat.lt_succ_of_le (min_le_right _ _))
  obtain ⟨a, bound, tail, spent⟩ := Packed.advance_trace pairedCode (j-i)
    (some (copyPoint I i).1) (copyPoint I i).2
  refine ⟨a + (recordBoundary I.n+i), by omega, front.append tail, ?_⟩
  intro live
  rw [spent live]
  omega

end HasseCounting.Stack.SampleSweep.Segment
