import HassePackedStep
import HasseEntrySamples
import HasseEntryLiteral

/-! Reconstruct the original, unshortened table at the first
instruction of Lagrange interpolation. Only the proof expands words. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def packedTable (n W : ℕ) : List ℕ → Packed.Tape
  | [] => []
  | t :: ts =>
    (Packed.word W t ++ Packed.word W (twoSample n t).toNat) ++ packedTable n W ts

theorem packed_table (I : Input) (h : (Exec.core I).length = 0) (j W : ℕ)
    (ts : List ℕ) (ok : ∀ t ∈ ts, t ∈ Reader.retained I) :
    Packed.expand (packedTable I.n W ts) =
      (ts.map (record W (numerator I j))).flatten := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have order : Points.order I j = [] :=
      List.length_eq_zero_iff.mp ((Points.pick_length I j).trans h)
    have pos : 0 ≤ twoSample I.n t :=
      Int.ediv_nonneg (PointEval.Two.numerator_nonneg t I.n) (Int.natCast_nonneg _)
    have eq : twoSample I.n t = numerator I j t := by
      have nz : (I.n.factorial : ℤ) ≠ 0 := by positivity
      rw [twoSample, empty_numerator I j t order (ok t List.mem_cons_self),
        Int.mul_ediv_cancel _ nz]
    have tail := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    rw [packedTable, Packed.expand_append, Packed.expand_append, Packed.expand_word,
      Packed.expand_word, Int.toNat_of_nonneg pos, eq, tail]; rfl

def allPoints (n : ℕ) := (List.range (n+49)).map (· + 1)

theorem all_points (I : Input) (h : (Exec.core I).length = 0) :
    allPoints I.n = Reader.retained I := by
  rw [← Reader.tableNodes_eq, h, Reader.zero_nodes]; rfl

/-- Include the parked subtotal, tuple, census and the entire caller.
The table is in increasing order, the sign bits included. -/
def packedRecords (I : Input) : Packed.Memory Bus :=
  let W := Reader.pairWidth 0 I.n
  let ts := allPoints I.n
  let rest := Replay.store (callCells I ⟨0,0,0⟩)
  fun x => match x with
    | .work (.reg .pw) => Packed.block true W
    | .work (.reg .idx) => Packed.block true ts.length
    | .work (.reg .tab) => packedTable I.n W ts
    | .work (.reg .den) => Packed.word W 1
    | k => Packed.plain (rest k)

theorem packed_records (I : Input) (h : (Exec.core I).length = 0) :
    Packed.unpack (packedRecords I) = wire.embed (before I ⟨0,0,0⟩)
      (output (context I 0) (width I) (Reader.retained I) (numerator I 0)) := by
  have wide : Reader.pairWidth 0 I.n = width I := by rw [width, h]
  have tab := packed_table I h 0 (width I) (Reader.retained I) (fun _ ht => ht)
  rw [records_eq] at tab
  dsimp only [Packed.unpack, packedRecords]
  rw [all_points I h, wide, callCells_eq]
  funext x
  cases x with
  | work y =>
    cases y with
    | reg r =>
      cases r <;> simp only [Packed.unpack, Packed.expand_block, Packed.expand_word,
        Packed.expand_plain, tab] <;> rfl
    | _ => exact Packed.expand_plain _
  | _ => exact Packed.expand_plain _

end HasseCounting.Stack.SampleSweep.Segment
