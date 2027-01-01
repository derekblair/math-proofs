import URMForestDigits
import URMForestBudget
import URMPostorderHistogram

/-!
The list evaluator and the scheduled forest controller give the same
padded answer. The histogram specification refers only to the graph
on vertex words, the two masks and the signed edge weights.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Residue
open URMBitRun.Graph URMChoice PacketGraph Post.Binary
open URMBitRun.Trial (Word)
variable {p w : ℕ} {es : List (URMBitRun.Graph.Row p w)}

theorem histogram (h : Simple.Promise es) :
    Histogram (PacketGraph.graph es) (input es) ((value es).map (digits es.length)) := by
  rw [recover h]
  exact histogram_of_valid (LinearOrder.lift' BitVec.toNat BitVec.toNat_injective)
    (PacketGraph.root h) (required h)

/-- Both input and output may have arbitrary suffixes. The same word
is produced by the direct algorithm and by the padded grid. The time
and peak expressions charge one call per local proposal and competition. -/
theorem end_to_end (h : Simple.Promise es) (tail : Word) :
    let m := es.length
    let R := PacketReply.field es
    let g := step (m := m) (w := w) (PacketGraph.capacity h)
    ∃ out : Word, evaluate (packet es ++ tail) = some (tail,out) ∧ out.length = R+1 ∧
      (∀ more : Word,
        let z := consume m w R (out ++ more)
        z.2 = more ∧ Histogram (PacketGraph.graph es) (input es) (z.1.map (digits m))) ∧
      let final : SignedPacket.State := .emit tail.reverse (Readout.finish [] out)
      ∃ n, n ≤ SignedPacket.time es tail ∧
        URMBitRun.Span g SignedPacket.cells (SignedPacket.peak es tail)
          (.play ⟨Setup.input es tail,0,0⟩) n final ∧ g final = none := by
  obtain ⟨_,len,trace⟩ := run h tail
  refine ⟨output es,packet_eq h tail,len,?_,trace⟩
  intro more
  rw [consume_eq h]
  exact ⟨rfl,histogram h⟩

/-- Projecting the same histogram gives the result of the controller
with the split, addition and comparison passes. -/
theorem score (h : Simple.Promise es) (tail : Word) :
    let R := PacketReply.field es
    let g := Ordered.Ripple.step R
    ∃ (out : Word) (ans : Post.Binary.Answer),
      Histogram (PacketGraph.graph es) (input es) ans ∧ Bitmap.unpack R out = ans.map Prod.fst ∧
      out.length = R+1 ∧
      let final : RipplePacket.State := .emit tail.reverse (Readout.finish [] out)
      ∃ n, n ≤ RipplePacket.time es tail ∧
        URMBitRun.Span g RipplePacket.cells (RipplePacket.peak es tail)
          (.play ⟨Setup.input es tail,0,0⟩) n final ∧ g final = none := by
  obtain ⟨eq,len,trace⟩ := Ordered.Ripple.run (seed es.length) h tail
  refine ⟨_,_,histogram h,?_,len,trace⟩
  rw [Option.map_map]
  exact eq

end URMForestLift.Reduction.Summary.Bits.Program.Residue
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.histogram
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.end_to_end
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.score
