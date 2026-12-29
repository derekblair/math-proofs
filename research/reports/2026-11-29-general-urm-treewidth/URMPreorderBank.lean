import URMAllocationStackCost
import URMOperandWord

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
open Forest.Stream.Returns (Head)
open Forest.Stream.OperandTape (putWord putWord_eq getWord getWord_eq vacate vacate_length)
open Sequential (record fetch_record)

variable {b d : ℕ}

def width (b d : ℕ) := Routing.spanBits (1+d) b

def layout (b d : ℕ) : Routing.Layout (Bank b d) (width b d) :=
  (Routing.flagBit.pair (Routing.raw d)).vector b

def image (r : Bank b d) := record (layout b d) r

theorem image_length (r : Bank b d) : (image r).length = width b d := by
  simp only [image,record,List.length_ofFn]

theorem image_ne (r : Bank (b+1) d) : (image r).reverse ≠ [] := by
  intro empty
  have h := congrArg List.length empty
  simp only [List.length_reverse,image_length,width,Routing.spanBits,List.length_nil] at h
  omega

/-- A frame is the bank for the pending right child. No address,
node identifier or return code is part of it. -/
def save (r : Bank b d) (s : Head) := putWord (image r) s 0

theorem save_eq (r : Bank b d) (s f : List Bool) :
    save r ⟨s,f⟩ = (⟨(image r).reverse ++ s,vacate (image r) f⟩,2*width b d) := by
  rw [save,putWord_eq,image_length,zero_add]

/-- The pop restores the forward word in a register. Charge the
sequential decoder once in addition to the two units per pop. -/
def restore (b d : ℕ) (s : Head) : Bank b d × Head × ℕ :=
  let x := getWord (width b d) s.live s.free [] 0
  let y := Sequential.fetch (layout b d) x.bits
  (y.value,x.pos,x.cost+y.reads)

theorem restore_eq (r : Bank b d) (s f : List Bool) :
    restore b d ⟨(image r).reverse ++ s,f⟩ =
      (r,⟨s,image r ++ f⟩,3*width b d) := by
  have read := getWord_eq (image r).reverse s f [] 0
  simp only [List.length_reverse,image_length,List.reverse_reverse,List.append_nil,zero_add] at read
  have decode : Sequential.fetch (layout b d) (image r) = ⟨r,[],width b d⟩ := by
    simpa only [List.append_nil,image] using fetch_record (layout b d) r []
  simp only [restore,read,decode]
  rw [show 2*width b d+width b d = 3*width b d by omega]

/-- Extent at the save and after a later pop. The intervening
subtree may have overwritten and returned a different free side. -/
theorem sibling (r : Bank b d) (s f g : List Bool) :
    let x := (save r ⟨s,f⟩).1
    let y := (restore b d ⟨x.live,g⟩).2.1
    x.live.length + x.free.length = s.length + max (width b d) f.length ∧
    y.live.length + y.free.length = x.live.length + g.length := by
  simp only [save_eq,restore_eq,List.length_append,List.length_reverse,image_length,vacate_length]
  constructor <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.image_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.image_ne
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.save_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.restore_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.sibling
