import URMPreorderBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
open Forest.Stream.Returns (Head getBit)
open Forest.Stream.OperandTape (putWord putWord_eq vacate)
variable {b d : ℕ}

/-- Advance the input head while filling the endpoint wires.
The padding branch is unreachable on the prefixes below. -/
def name : (k : ℕ) → Head → Bus k × Head
  | 0, h => (Fin.elim0,h)
  | k+1, h =>
    let a := (getBit h).getD (false,h)
    let z := name k a.2
    (Fin.cases a.1 z.1,z.2)

theorem name_eq (x : Bus d) (s f : List Bool) :
    name d ⟨List.ofFn x ++ s,f⟩ = (x,⟨s,(List.ofFn x).reverse ++ f⟩) := by
  induction d generalizing f with
  | zero =>
    have e : (Fin.elim0 : Bus 0) = x := funext fun i => Fin.elim0 i
    simp only [name,List.ofFn_zero,List.nil_append,List.reverse_nil,e]
  | succ d ih =>
    have e : (Fin.cases (x 0) (fun i => x i.succ) : Bus (d+1)) = x := by
      funext i
      cases i using Fin.cases <;> simp
    rw [List.ofFn_succ,List.cons_append,name]
    simp only [getBit,Option.getD_some,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append,e]

/-- The output is a fresh head. Forward writes accumulate the
reversed outline. No output cells are popped during the scan. -/
def send (xs dst : List Bool) : List Bool × ℕ :=
  let z := putWord xs ⟨dst,[]⟩ 0
  (z.1.live,z.2)

theorem send_eq (xs dst : List Bool) :
    send xs dst = (xs.reverse ++ dst,2*xs.length) := by
  simp only [send,putWord_eq,zero_add]

/-- Deliver the address before the child. A miss pushes a mark
right away. The stop is written only on a hit or exhaustion. -/
def address : (k : ℕ) → Bus k → List Bool → List Bool × ℕ
  | 0, _, dst => (false::dst,3)
  | k+1, a, dst =>
    if a 0 then (false::dst,7)
    else
      let z := address k (fun i => a i.succ) (true::dst)
      (z.1,6+z.2)

theorem address_eq (a : Bus b) (dst : List Bool) :
    let z := putSlot b a []
    address b a dst = (z.1.reverse ++ dst,4*z.2+2*z.1.length+1) := by
  induction b generalizing dst with
  | zero => rfl
  | succ b ih =>
    simp only [address,putSlot]
    split
    · rfl
    · simp only [ih,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      congr 1 <;> omega

theorem put_append (a : Bus b) (s : List Bool) :
    putSlot b a s = ((putSlot b a []).1 ++ s,(putSlot b a []).2) := by
  simp only [Stamp.tag_eq,List.append_nil]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.name_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.send_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.address_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.put_append
