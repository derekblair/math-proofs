import URMAllocationStamp

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp
open URMTreewidth
open Forest.Stream.Returns (Head putBit)
variable {b d : ℕ}

structure Written where
  dest : Head
  cost : ℕ

/-- The header bits and fixed words arrive last bit first. The
word order is supplied here. No bit of the previous suffix is read. -/
def send (xs : List Bool) (w : Written) : Written :=
  xs.foldr (fun x y => ⟨putBit x y.dest,y.cost+2⟩) w

theorem send_eq (xs : List Bool) (w : Written) :
    send xs w = ⟨placed xs w.dest,w.cost+2*xs.length⟩ := by
  induction xs with
  | nil => simp [send,placed] <;> rfl
  | cons x xs ih =>
    change Written.mk (putBit x (send xs w).dest) ((send xs w).cost+2) = _
    rw [ih]
    simp only [put_eq,List.length_cons]
    congr 1 <;> omega

def address (a : Bus b) (w : Written) : Written :=
  let r := stamp a [] w.dest
  ⟨r.dest,w.cost+r.cost⟩

theorem address_eq (a : Bus b) (w : Written) :
    address a w = ⟨placed (putSlot b a []).1 w.dest,
      w.cost+(4*(putSlot b a []).2+2*(putSlot b a []).1.length+1)⟩ := by
  obtain ⟨_,out,fee⟩ := stamp_eq a [] w.dest
  simp only [address,out,fee]

def billed (w : Written) (g : ℕ) : Written := ⟨w.dest,w.cost+g⟩

/-- Visit the right child first so the left writes directly
above it. Both see the parent's immutable slot bank. Only the
destination head, with its stale side, crosses the sibling boundary. -/
def writeTree : NiceTD (Bus d) → Bank b d → Head → Written
  | .leaf, _, h => send [false,false] ⟨h,0⟩
  | .introV x c, r, h =>
    let i := seek (matchesWord r x)
    let u := storeWord r i.value (false,zero d)
    let y := writeTree c u.value h
    billed (send [true,false,false] (address i.value y)) (i.gates+u.gates)
  | .forgetV x c, r, h =>
    let i := seek (unused r)
    let u := storeWord r i.value (true,x)
    let y := writeTree c u.value h
    billed (send [true,false,true] (address i.value y)) (i.gates+u.gates)
  | .introE x z c, r, h =>
    let i := seek (matchesWord r x)
    let j := seek (matchesWord r z)
    let y := send (List.ofFn x) (send (List.ofFn z) (writeTree c r h))
    billed (send [true,true] (address i.value (address j.value y))) (i.gates+j.gates)
  | .join l c, r, h =>
    let right := writeTree c r h
    let left := writeTree l r right.dest
    billed (send [false,true] left) right.cost

def calls : NiceTD (Bus d) → ℕ
  | .leaf => 0
  | .introV _ c | .forgetV _ c => calls c+1
  | .introE _ _ c => calls c+2
  | .join l c => calls l + calls c

theorem calls_le (c : NiceTD (Bus d)) (r : Bank b d) :
    calls c ≤ (translate c r).bits.length := by
  induction c generalizing r with
  | leaf => exact Nat.zero_le _
  | introV x c ih =>
    have h := ih (storeWord r (seek (matchesWord r x)).value (false,zero d)).value
    simp only [calls,translate,tag_eq,List.length_cons,List.length_append]
    omega
  | forgetV x c ih =>
    have h := ih (storeWord r (seek (unused r)).value (true,x)).value
    simp only [calls,translate,tag_eq,List.length_cons,List.length_append]
    omega
  | introE x z c ih =>
    have h := ih r
    simp only [calls,translate,tag_eq,List.length_cons,List.length_append]
    omega
  | join l c il ic =>
    have h := Nat.add_le_add (il r) (ic r)
    simp only [calls,translate,List.length_cons,List.length_append]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.send_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.address_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.calls_le
