import HasseUnitPackets
import HasseGuideRestore

/-! Strict packet acceptance on the seven registers at the actual
sample width. Keep the first, middle, penultimate and final rows
separate so reduction never visits a list of width many bits.
Mounting the routine in the full paired program is a separate test. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.UnitPackets
open Replay.Batch WidthPackets DivisionGaps Routines
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 512

private def zeros (n : ℕ) : Tape := if n = 0 then [] else [(false,⟨n,0⟩)]

private def registers (f q : Tape) : File Alu :=
  [(.factor,f),(.operand,(true,Span.one) :: zeros pad),(.acc,zeros DivisionGaps.width),
   (.saved,[]),(.result,[]),(quo,q),(lhs,[])]

/-- After i zero dispatches the consumed marks appear on the quotient. -/
def fileAt (i : ℕ) :=
  registers (zeros (pad-i) ++ [(true,Span.one)]) (zeros i)

def returned := registers [] ((true,Span.one) :: zeros pad)

def dispatch : DivPhase ⊕ Unit := .inl (.run false false .start)
def release : DivPhase ⊕ Unit := .inl (.dropR false false)

private def cmpPC := MatchPC.known (DivPhase ⊕ Unit)

private theorem first :
    readTile divPass.prog cmpPC dispatch (fileAt 0) ⟨bands pad false,1⟩ .flat =
      some (some dispatch,fileAt 1) := by decide +kernel

private theorem middle :
    readTile divPass.prog cmpPC dispatch (fileAt 1) ⟨bands pad false,pad-2⟩ (.cycle 13) =
      some (some dispatch,fileAt (pad-1)) := by decide +kernel

private theorem penultimate :
    readTile divPass.prog cmpPC dispatch (fileAt (pad-1)) ⟨bands pad false,1⟩ .flat =
      some (some dispatch,fileAt pad) := by decide +kernel

private theorem last :
    readTile divPass.prog cmpPC dispatch (fileAt pad) ⟨bands pad true,1⟩ .flat =
      some (some dispatch,returned) := by decide +kernel

private theorem failed_dispatch :
    readTile divPass.prog cmpPC dispatch returned ⟨[strip 1 5],1⟩ .flat =
      some (some release,returned) := by decide +kernel

theorem strict_registers :
    Accepts divPass.prog (MatchPC.known (DivPhase ⊕ Unit)) dispatch release
      (fileAt 0) returned (packets pad) :=
  (accepts_tile first).append ((accepts_tile middle).append
    ((accepts_tile penultimate).append ((accepts_tile last).append (accepts_tile failed_dispatch))))

theorem sample_sizes :
    49 * Div.ticks DivisionGaps.width DivisionGaps.width = 1063773052897430610425671769409705 ∧
    total 12 = 4892699161725189 ∧ total 12 - total 8 = 1630899720578035 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.UnitPackets
