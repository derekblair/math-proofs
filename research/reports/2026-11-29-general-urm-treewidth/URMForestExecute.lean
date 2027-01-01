import URMForestResidue

/-!
Route the radix payload through the full padded trial grid. The
coefficient operations and local proposal generation are still calls.
The controller family uses only the edge count and two word widths.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Residue
open URMBitRun.Graph URMChoice Ordered.Mass PacketGraph
open URMBitRun.Trial (Word)
attribute [local instance] ForestTrial.eqKey
variable {p w t m R : ℕ} {es : List (URMBitRun.Graph.Row p w)}

def value (es : List (URMBitRun.Graph.Row p w)) :=
  solve (seed es.length) (instructions (input es) (width es) (td (tree es)))

def output (es : List (URMBitRun.Graph.Row p w)) :=
  reply es.length w (PacketReply.field es) (value es)

theorem local_best (t : ℕ) (le : length m w ≤ R) :
    compete le = Ordinal.best (format t le) (alg (seed m) (Bitmap.width m w) t) := by
  funext x y
  simp only [compete,Ordinal.best,format,codec,alg]

theorem limited (t : ℕ) (le : length m w ≤ R) :
    Ledger.Limited (compete le) (family le t) R := by
  rw [local_best t le]
  exact Ordinal.limited (format t le) (alg (seed m) (Bitmap.width m w) t)

set_option maxHeartbeats 800000 in
theorem answer (h : Simple.Promise es) :
    let le : length es.length w ≤ PacketReply.field es := PacketGraph.capacity h
    let R := PacketReply.field es
    Readout.answer (compete le) (family le (width es)) (Width.proposal (width es+1))
      (Ruler.query (width es+1)) R (tree es) = output es ∧
    decode es.length w (output es) = value es := by
  have size : Bitmap.width (Simple.records (tree es)).length w ≤ Bitmap.width es.length w :=
    by rw [Bitmap.length h]
  obtain ⟨rootEq,bound⟩ := Ordered.probe_table (model (seed es.length) _ _) (tree es) size
  have eq : value es = solve (seed es.length) (program (tree es)) := by
    rw [value,numbered h]
    rfl
  let t := width es
  let le : length es.length w ≤ PacketReply.field es := PacketGraph.capacity h
  let a := alg (seed es.length) (Bitmap.width es.length w) t
  have law : Typed.Laws a (codec t es.length w (PacketReply.field es))
      (compete le) (family le t) (Width.proposal (t+1)) := by
    rw [local_best t le]
    exact Ordinal.laws (format t le) a (fits _ _ _)
  constructor
  · have zero : (codec t es.length w (PacketReply.field es)).key (ForestKey.empty (t+1)) =
        Ruler.query (t+1) := ForestKey.root _
    erw [← zero,Typed.answer law (tree es) (ForestKey.empty (t+1)),rootEq]
    unfold output
    rw [eq]
    rfl
  · apply Residue.exact
    rw [eq]
    exact bound

theorem run (h : Simple.Promise es) (tail : Word) :
    let g := step (m := es.length) (w := w) (PacketGraph.capacity h)
    let z : SignedPacket.State := .emit tail.reverse (Readout.finish [] (output es))
    decode es.length w (output es) = value es ∧
    (output es).length = PacketReply.field es+1 ∧
    ∃ n, n ≤ SignedPacket.time es tail ∧
      URMBitRun.Span g SignedPacket.cells (SignedPacket.peak es tail)
        (.play ⟨Setup.input es tail,0,0⟩) n z ∧ g z = none := by
  let le : length es.length w ≤ PacketReply.field es := PacketGraph.capacity h
  have lim := limited (width es) le
  have r := ZeroProbe.execute Pending.writer es tail (Pending.produces es tail) lim
    (Uniform.computes lim (Uniform.compiled (family le) _) w (tree es).nodes
      (Tape.file (tree es)).length)
  dsimp only at r
  erw [(answer h).1] at r
  exact ⟨(answer h).2,r⟩

end URMForestLift.Reduction.Summary.Bits.Program.Residue

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.limited
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.answer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.run
