import URMPostorderGraphSignedPlan
import URMPostorderGraphPendingCost
import URMPostorderGraphOperate

/-!
An instance of the existing trial controller when the bitmap fits its
key field. This is a family in two lengths. The controller sees only
the packet and suffix. The list evaluator in SignedPlan has no slot
restriction and determines both field lengths itself.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.SignedPacket
open Trial Script
variable {p w t s R : Nat} {es : List (Row p w)}

def Room (t : Nat) := Bitmap.size t ≤ Width.key (t+1)

theorem eight (t : Nat) (h : t+1 ≤ 8) : Room t := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Room <;> decide

theorem nine : ¬Room 8 := by unfold Room; decide

private theorem count (d : Code p w t) : (Simple.records d).length ≤ d.nodes := by
  induction d <;> simp only [Simple.records,URMSeparator.Slots.Tree.nodes,List.length_append,
    List.length_singleton,List.length_nil] <;> omega

theorem data (ok : Simple.Promise es) : Bitmap.width es.length w ≤ PacketReply.field es := by
  have d := count (tree es)
  rw [Bitmap.length ok] at d
  have a := Nat.log2_le_self es.length
  have c : 1 ≤ Ruler.coeff (width es+1) (tree es).nodes := by unfold Ruler.coeff; omega
  have l := Nat.mul_le_mul_left ((tree es).nodes+1) c
  rw [Nat.mul_one] at l
  unfold Bitmap.width PacketReply.field Ruler.width
  omega

def family (s R : Nat) : Uniform.Family := fun t =>
  if h : Bitmap.size t ≤ Width.key (t+1) ∧ s ≤ R then Bitmap.offer h.1 h.2
  else fun _ _ _ _ => none

theorem implemented (room : Room t) (le : s ≤ R) :
    Uniform.Implements (Uniform.compile (family s R)) (Bitmap.offer room le) := by
  have e : family s R t = Bitmap.offer room le := dite_eq_left ⟨room,le⟩
  rw [← e]
  exact Uniform.compiled _ _

abbrev Front := Pipeline.State (RouteFields.State Pending.Work)
abbrev State := ZeroProbe.State Front Uniform.State

def step (s R : Nat) := ZeroProbe.step (Handoff.run Pending.writer
  (Commit.handle (Dispatch.route (Uniform.worker (Bitmap.compete s R)
    (Uniform.compile (family s R))))))

noncomputable def cells : State → Nat :=
  ZeroProbe.cells (Index.used (Handoff.cost Pending.writer (Commit.bits Uniform.cells)))

def time (es : List (Row p w)) (tail : Word) :=
  let b := width es+1
  let C := (Tape.file (tree es)).length
  let R := PacketReply.field es
  Session.time es tail (Pipeline.time es (Pending.time es))
    (Dispatch.delay (Width.key b) R C (Uniform.time b R C)) +
    ZeroProbe.extra b (tree es).nodes w

def peak (es : List (Row p w)) (tail : Word) :=
  let t := width es
  let b := t+1
  let C := (Tape.file (tree es)).length
  let D := (tree es).nodes
  let R := PacketReply.field es
  let base := Session.peak es tail (Pipeline.space es tail (Pending.space es tail))
    (Dispatch.charge t (Width.key b) R D C (Uniform.space t R D C))
  ZeroProbe.peak base tail.length b D w

theorem run (ok : Simple.Promise es) (room : Room (width es)) (tail : Word) :
    let s := Bitmap.width es.length w
    let R := PacketReply.field es
    let out := Bitmap.reply s R (Reference.solve es)
    let z : State := .emit tail.reverse (Readout.finish [] out)
    let g := step s R
    Bitmap.unpack s out = Reference.solve es ∧ out.length = R+1 ∧
    ∃ n, n ≤ time es tail ∧
      Span g cells (peak es tail) (.play ⟨Setup.input es tail,0,0⟩) n z ∧ g z = none := by
  have le := data ok
  have lim := Bitmap.limited room le
  have r := ZeroProbe.execute Pending.writer es tail (Pending.produces es tail) lim
    (Uniform.computes lim (implemented room le) w (tree es).nodes (Tape.file (tree es)).length)
  have pos : 1 ≤ Width.proposal (width es+1) := Nat.succ_pos _
  have eq := Bitmap.answer ok room le pos
  dsimp only at r
  erw [eq] at r
  exact ⟨Bitmap.decoded ok _,r⟩

end URMBitRun.Graph.SignedPacket

#print axioms URMBitRun.Graph.SignedPacket.eight
#print axioms URMBitRun.Graph.SignedPacket.nine
#print axioms URMBitRun.Graph.SignedPacket.data
#print axioms URMBitRun.Graph.SignedPacket.implemented
#print axioms URMBitRun.Graph.SignedPacket.step
#print axioms URMBitRun.Graph.SignedPacket.run
