import HasseDivisionSchedule
import HasseWidthPackets

/-! Five fixed packets for the unsigned pass of one divided by one.
After the first row the quotient tape is nonempty. The repeated
rows leave at least one zero before the final factor bit. The last
two successful dispatches and the failed dispatch are separate. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.UnitPackets
open Replay.Batch Replay.Columns WidthPackets
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- The argument counts the zero columns above the low divisor bit. -/
def bands (w : ℕ) (last : Bool) : Row :=
  [strip 1 (if last then 7 else 6), strip 1 923, strip w 793,
   strip 1 (if last then 29 else 28), strip w 793, strip 1 923, strip 1 5,
   strip 1 923, strip w 793, strip 1 5, strip w 793, strip 1 923, strip 1 5]

def packets (w : ℕ) : List Packet :=
  [flat (bands w false), (.cycle 13,⟨bands w false,w-2⟩),
   flat (bands w false), flat (bands w true), flat [strip 1 5]]

private theorem strip_cons (i n z : ℕ) (bs : Row) :
    expand i (strip n z :: bs) = List.replicate n z ++ expand i bs := by
  have sz : (strip n z).1.size i = n := by simp [strip,Span.size,Span.val]
  rw [expand,List.flatMap_cons,sz] <;> rfl

private theorem leading (i w : ℕ) :
    expand i (bands w false) = unitRow w := by
  simp only [bands,strip_cons,unitRow,unitPair,List.append_assoc] <;> rfl

private theorem final_row (i w : ℕ) :
    expand i (bands w true) = unitLast w := by
  simp only [bands,strip_cons,unitLast,unitPair,List.append_assoc] <;> rfl

private theorem flat_eq (bs : Row) : (flat bs).words = expand 0 bs := by
  change expand 0 bs ++ [] = _
  rw [List.append_nil]

private theorem cycle_eq (w n : ℕ) :
    Packet.words (.cycle 13,⟨bands w false,n⟩) =
      (List.replicate n (unitRow w)).flatten := by
  simp only [Packet.words,Tile.expand,leading]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,
      List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]

theorem exact_words (w : ℕ) (h : 3 ≤ w) :
    (packets w).flatMap Packet.words = DivisionGaps.localWords (w+1) := by
  have split : (List.replicate w (unitRow w)).flatten =
      unitRow w ++ ((List.replicate (w-2) (unitRow w)).flatten ++ unitRow w) := by
    have eq : List.replicate w (unitRow w) = List.replicate (w-2+1+1) (unitRow w) := by
      exact congrArg (fun n => List.replicate n (unitRow w)) (by omega)
    rw [eq,List.replicate_succ,List.flatten_cons,List.replicate_succ',List.flatten_append,
      List.flatten_cons,List.flatten_nil,List.append_nil]
  rw [DivisionGaps.localWords,unit_division,split]
  simp only [packets,List.flatMap_cons,List.flatMap_nil,List.append_nil,flat_eq,
    cycle_eq,leading,final_row,strip_cons,List.append_assoc] <;> rfl

theorem duration (w : ℕ) (h : 3 ≤ w) :
    ((packets w).flatMap Packet.words).length = Div.ticks (w+1) (w+1) := by
  have len (n : ℕ) : (List.replicate n (unitRow w)).flatten.length = n*(4*(w+1)+5) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons,List.length_append,unit_length,ih,
        Nat.succ_mul,Nat.add_comm]
  have last : (unitLast w).length = 4*(w+1)+5 := by
    simp only [unitLast,unitPair,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil]
    omega
  rw [exact_words w h,DivisionGaps.localWords,unit_division,List.length_append,len,
    List.length_append,last,Div.ticks,Nat.succ_mul w]
  simp only [List.length_cons,List.length_nil]
  omega

end HasseCounting.Stack.SampleSweep.Segment.Witness.UnitPackets
