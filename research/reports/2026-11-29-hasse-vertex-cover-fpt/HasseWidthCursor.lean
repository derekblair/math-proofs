import HasseWidthMount
import HassePairedRestore
import HasseEntryJump
import HasseRecordBoundary

/-! Direct access throughout the width builder of the paired program.
Only the short grid and scale preparation is replayed to read the
untouched local registers. It can be shared by all queries. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def widthBoundary (n : ℕ) := entryFrontTicks n + entryDistance n

def widthRest (I : Input) : Store Reg :=
  let front := entryFront pairedSite I ⟨0,0,0⟩
  fun k => Replay.store front.2.2 (wire.map k)

private theorem width_rest (I : Input) (h : (Exec.core I).length = 0) :
    widthRest I = scaled (context I 0) (limit I) (bit I 0) (Reader.scale 0) := by
  let d : Cut := ⟨0,0,0⟩
  obtain ⟨l, tr⟩ := entry_scale_trace pairedSite I h d
  obtain ⟨u, store, run⟩ := Replay.follow tr (callCells I d) (callCells_eq I d) 0
  rw [Nat.zero_add] at run
  change entryFront pairedSite I ⟨0,0,0⟩ = (0, some l, u) at run
  funext k
  dsimp only [widthRest]
  rw [run]
  change Replay.store u (wire.map k) = _
  rw [store, Rename.embed_map] <;> rfl

def packWidth (rest : Store Bus) (v : Packed.Memory Reg) : Packed.Memory Bus :=
  fun k => match wire.inv k with
    | none => Packed.plain (rest k)
    | some r => v r

theorem pack_width (rest : Store Bus) (v : Packed.Memory Reg) :
    Packed.unpack (packWidth rest v) = wire.embed rest (Packed.unpack v) := by
  funext k
  dsimp only [Packed.unpack, packWidth, Rename.embed]
  cases wire.inv k with
  | none => exact Packed.expand_plain _
  | some => rfl

def widthPoint (I : Input) (j : ℕ) : Label pairedBody.Lbl × Packed.Memory Bus :=
  let x := (widthRoute 66283 I.n (widthRest I)).point j
  (widthLabel pairedSite x.1, packWidth (Replay.store (callCells I ⟨0,0,0⟩)) x.2)

theorem width_trace (I : Input) (h : (Exec.core I).length = 0) (j : ℕ)
    (lt : j < finishCost 66283 I.n) :
    Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
      (some (widthPoint I j).1) (Packed.unpack (widthPoint I j).2) (widthBoundary I.n + j) := by
  have pos := width_position pairedSite I h ⟨0,0,0⟩ (widthRest I) (width_rest I h) j lt
  dsimp only [widthPoint]
  rw [pack_width, callCells_eq, widthBoundary,
    show entryFrontTicks I.n + entryDistance I.n + j =
      (entryFrontTicks I.n + j) + entryDistance I.n by omega]
  exact (first_entry I h).append pos

/-- Issue a single instruction at the calculated source. It agrees
with both full decoders, all the way to the failed pop of base. -/
theorem width_edge (I : Input) (h : (Exec.core I).length = 0) (j : ℕ)
    (lt : j < finishCost 66283 I.n) :
    let hit := some (Packed.edge pairedCode (widthPoint I j).1 (widthPoint I j).2)
    (pairedLog I)[widthBoundary I.n+j]? = hit ∧
      restoreAt (pairedBlocks I) (widthBoundary I.n+j) = hit := by
  have eq := Packed.log_edge (paired_log I).1 (width_trace I h j lt)
  exact ⟨eq, (restore_at _ _).trans eq⟩

end HasseCounting.Stack.SampleSweep.Segment
