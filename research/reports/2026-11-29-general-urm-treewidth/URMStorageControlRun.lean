import URMStorageControlDecrease
import URMStorageControlTurn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- Only a halted machine returns. The lexicographic measure is
used in the termination proof and never supplied to the head logic. -/
def runNode (x : Node) (p : ℕ) : Node × ℕ :=
  match h : move x with
  | none => (x,p)
  | some (k,y) => runNode y (p+k)
termination_by (phaseRank x,localRank x)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (phaseRank y,localRank y) (phaseRank x,localRank x)
  rcases move_earlier h with lt | ⟨eq,lt⟩
  · apply Prod.Lex.left
    exact lt
  · rw [eq]
    apply Prod.Lex.right
    exact lt

theorem runNode_path {x y : Node} {p q : ℕ}
    (tr : Path x p y q) (stop : move y = none) :
    runNode x p = (y,q) := by
  revert stop
  induction tr with
  | stop =>
    intro done
    rw [runNode]
    simp only [done]
  | tick go _ ih =>
    intro done
    rw [runNode]
    simp only [go]
    exact ih done

def beginPick (xs f : List Bool) (v : Pack) := Node.next ⟨xs,f⟩ false v.field v.stack

def endPick (xs f : List Bool) (v : Pack) :=
  let r := scanRows xs f ⟨v,false⟩
  let z := capture xs f v
  Node.halt r.1 r.2.lock z.data.field z.data.stack z.output

theorem capture_path (xs f : List Bool) (v : Pack) :
    Path (beginPick xs f v) v.work (endPick xs f v) (capture xs f v).data.work := by
  let r := scanRows xs f ⟨v,false⟩
  exact (rows_path xs f ⟨v,false⟩).join (settle_path r.1 r.2)

theorem runNode_eq (xs f : List Bool) (v : Pack) :
    runNode (beginPick xs f v) v.work = (endPick xs f v,(capture xs f v).data.work) :=
  runNode_path (capture_path xs f v) rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.runNode_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.capture_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.runNode_eq
