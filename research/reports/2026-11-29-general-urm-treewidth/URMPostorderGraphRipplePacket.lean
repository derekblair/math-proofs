import URMPostorderGraphRippleWorker
import URMPostorderGraphFullScore

/-!
Across the entire padded grid the callback now supplies a key and
two score words. A hit on that grid runs the split and ripple adder
before the measured insertion. The key rule and operand construction
are still a single call, including any rival normalization.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.RipplePacket
open Trial Script SignedPacket
variable {p w : Nat} {es : List (Row p w)}

abbrev State := ZeroProbe.State Front RippleWorker.State

def step (R : Nat) := ZeroProbe.step (Handoff.run Pending.writer
  (Commit.handle (Dispatch.route (RippleWorker.worker
    (Uniform.compile (Operands.family R))))))

noncomputable def cells : State → Nat :=
  ZeroProbe.cells (Index.used (Handoff.cost Pending.writer (Commit.bits RippleWorker.cells)))

def time (es : List (Row p w)) (tail : Word) :=
  let b := width es+1
  let C := (Tape.file (tree es)).length
  let R := PacketReply.field es
  Session.time es tail (Pipeline.time es (Pending.time es))
    (Dispatch.delay (Width.key b) R C (RippleWorker.time b R C)) +
    ZeroProbe.extra b (tree es).nodes w

def peak (es : List (Row p w)) (tail : Word) :=
  let t := width es
  let b := t+1
  let C := (Tape.file (tree es)).length
  let D := (tree es).nodes
  let R := PacketReply.field es
  let base := Session.peak es tail (Pipeline.space es tail (Pending.space es tail))
    (Dispatch.charge t (Width.key b) R D C (RippleWorker.space t R D C))
  ZeroProbe.peak base tail.length b D w

theorem run (ok : Simple.Promise es) (room : Room (width es)) (tail : Word) :
    let R := PacketReply.field es
    let out := Bitmap.reply R R (Reference.solve es)
    let z : State := .emit tail.reverse (Readout.finish [] out)
    let g := step R
    Bitmap.unpack R out = Reference.solve es ∧ out.length = R+1 ∧
    ∃ n, n ≤ time es tail ∧
      Span g cells (peak es tail) (.play ⟨Setup.input es tail,0,0⟩) n z ∧ g z = none := by
  have le := data ok
  have large : 0 < PacketReply.field es := by unfold Bitmap.width at le; omega
  have fit := Nat.le_refl (PacketReply.field es)
  have lim := Bitmap.limited room fit
  have r := ZeroProbe.execute Pending.writer es tail (Pending.produces es tail) lim
    (RippleWorker.computes large lim (Operands.implemented room _)
      (Operands.candidate room _) w (tree es).nodes (Tape.file (tree es)).length)
  have pos : 1 ≤ Width.proposal (width es+1) := Nat.succ_pos _
  obtain ⟨eq,decode⟩ := Bitmap.full ok room le pos
  dsimp only at r
  erw [eq] at r
  exact ⟨decode,r⟩

end URMBitRun.Graph.RipplePacket

#print axioms URMBitRun.Graph.RipplePacket.step
#print axioms URMBitRun.Graph.RipplePacket.run
