import URMDirectFineInput
import URMHeaderTapesLink
import URMHeaderBound

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Linker Linker.Allocation Linker.Allocation.Preorder
open Returns (Head)
open OperandTape (vacate vacate_length)
open Sequential.Serial.Ribbon
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (transfer transfer_eq)
variable {t k : ℕ}

/-- Preserve the destination of the actual turn in Preorder.place. -/
def turned (r : Allocation.Bank (t+1) (k+1)) (x : Head) (g : List Bool) : Head :=
  let y := Preorder.tapes (EdgeTape.capture r x g).device
  (transfer ⟨y.out,[]⟩ y.input).dst

theorem turned_eq (c : NiceTD (Bus (k+1))) (r : Allocation.Bank (t+1) (k+1))
    (ds l g : List Bool) :
    let y := (translate c r).bits
    let f := (treeBits c).reverse ++ l
    turned r ⟨treeBits c ++ ds,l⟩ g = ⟨y ++ ds,vacate y.reverse f⟩ := by
  simp only [turned,EdgeTape.capture_eq,Preorder.drain_eq]
  simp only [Preorder.load_eq,Preorder.drive_eq,Preorder.complete]
  simp only [Preorder.tapes,Preorder.encode,Preorder.finishAt,transfer_eq,Spindle.turn,
    EdgeTape.pour_eq,List.reverse_reverse]

/-- After the controller has read y, only the unused part of f
survives under the newly vacated cells. -/
def oldSide (y f : List Bool) := y.reverse ++ vacate y.reverse f

theorem oldSide_length (y f : List Bool) :
    (oldSide y f).length = max f.length y.length := by
  simp only [oldSide,List.length_append,List.length_reverse,vacate_length]
  omega

theorem pass_outline (o : Producer.Outline (t+1) k) (ds f : List Bool) :
    let y := Producer.outlineBits o
    let h : Head := ⟨y ++ ds,vacate y.reverse f⟩
    let z : Head := ⟨ds,oldSide y f⟩
    Motion.Path h (2*y.length) z ∧ Spindle.cells h = Spindle.cells z ∧
      (∀ {α : Type} (ports : Control.Ports α) (v : α),
        Control.Fine.InputTrace ports o ds h.free v) := by
  intro y h z
  refine ⟨Control.Fine.read_bits y ds _,?_,fun {_} ports v => Control.Fine.input_trace ports o ds _ v⟩
  simp only [Spindle.cells,h,z,oldSide,List.length_append,List.length_reverse]
  omega

/-- The bank turns the dense suffix onto a fresh head. Only the
spent source changes when the original free side is retained. -/
theorem link_free (k t N n m g : ℕ) (w x : Head) (a : ℕ) (ds f s : List Bool) :
    EdgeTape.TagClock.Tapes.link k t N n m g w x a ⟨ds,f⟩ s =
      EdgeTape.TagClock.Tapes.link k t N n m g w x a ⟨ds,[]⟩ s := by
  simp only [EdgeTape.TagClock.Tapes.link,EdgeTape.TagClock.Tapes.build,EdgeTape.ReverseBank.flip_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.turned_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.oldSide_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.pass_outline
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.link_free
