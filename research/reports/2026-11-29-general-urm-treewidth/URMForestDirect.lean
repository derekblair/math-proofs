import URMForestExecute

/-!
The list implementation reads all dimensions from the packet. Use
exactly the controller's padded output layout so the same prefix reader
can consume either reply. The caller can append any further bits.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Residue
open URMBitRun.Graph URMChoice Ordered.Mass
open URMBitRun.Trial (Word)
attribute [local instance] ForestTrial.eqKey
variable {p w t : ℕ} {es : List (URMBitRun.Graph.Row p w)}

def direct (m R : ℕ) (d : Script.Code p w t) :=
  let a := alg (seed m) (Bitmap.width m w) t
  let v := Typed.probe (ForestKey.empty (t+1)) (Typed.solve a d)
  Readout.reply R (v.map (bits (m := m) (w := w) R))

def evaluate (xs : Word) : Option (Word × Word) := (plan xs).map fun q =>
  let m := (Simple.records q.tree).length
  let R := Ruler.width (q.width+1) q.tree.nodes q.w
  (q.tail,direct m R q.tree)

theorem direct_eq (h : Simple.Promise es) :
    direct es.length (PacketReply.field es) (tree es) = output es := by
  have size : Bitmap.width (Simple.records (tree es)).length w ≤ Bitmap.width es.length w :=
    by rw [Bitmap.length h]
  have eq := (Ordered.probe_table (model (seed es.length) _ _) (tree es) size).1
  dsimp only [direct,output,value]
  rw [PacketGraph.numbered h]
  erw [eq]
  rfl

theorem packet_eq (h : Simple.Promise es) (tail : Word) :
    evaluate (packet es ++ tail) = some (tail,output es) := by
  rw [evaluate,plan_eq,Option.map_some]
  dsimp only
  rw [Bitmap.length h]
  exact congrArg (fun z => some (tail,z)) (direct_eq h)

def consume (m w R : ℕ) (xs : Word) :=
  (decode m w (xs.take (R+1)),xs.drop (R+1))

theorem consume_eq (h : Simple.Promise es) (more : Word) :
    consume es.length w (PacketReply.field es) (output es ++ more) = (value es,more) := by
  have len := (run h []).2.1
  rw [consume,← len,List.take_left,List.drop_left,(answer h).2]

end URMForestLift.Reduction.Summary.Bits.Program.Residue
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.evaluate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.direct_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.packet_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.consume_eq
