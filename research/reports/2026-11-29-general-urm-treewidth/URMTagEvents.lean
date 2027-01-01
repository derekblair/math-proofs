import URMTagClockRoute
import URMTagClockCuts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.Stream.Returns (Head putBit)
open Forest.Stream.OperandTape (vacate vacate_length)
open Sequential.Serial.Ribbon.Spindle (cells)

/-- Audit output only. A push consumes the nearest free cell if there
is one. A read leaves the old bit behind. Each includes one movement. -/
inductive Event where
  | pop (bit : Bool)
  | push (bit fresh : Bool)
  | add (bit operand carry : Bool)
  | seed (carry : Bool)
  | test (carry : Bool)
  | short

def write (x : Bool) (h : Head) := Event.push x h.free.isEmpty

def work : List Event → ℕ
  | [] => 0
  | .pop _ :: es | .push _ _ :: es => 2 + work es
  | .add x y c :: es => (cell x y c).gates + work es
  | _ :: es => 1 + work es

def gain : List Event → ℕ
  | [] => 0
  | .push _ true :: es => 1 + gain es
  | _ :: es => gain es

def Bill (es : List Event) (n a : ℕ) : Prop :=
  work es = n ∧ gain es = a ∧ Event.short ∉ es

theorem append_cost (xs ys : List Event) :
    work (xs ++ ys) = work xs + work ys ∧ gain (xs ++ ys) = gain xs + gain ys := by
  induction xs with
  | nil => simp [work,gain]
  | cons e xs ih =>
    cases e with
    | push x fresh => cases fresh <;> simp [work,gain,ih.1,ih.2,add_assoc]
    | _ => simp [work,gain,ih.1,ih.2,cell,add_assoc]

theorem Bill.adjust {es : List Event} {n a m b : ℕ} (h : Bill es n a)
    (p : n = m) (q : a = b) : Bill es m b := p ▸ q ▸ h

theorem Bill.join {x y : List Event} {n a m b : ℕ} (h : Bill x n a) (k : Bill y m b) :
    Bill (x ++ y) (n+m) (a+b) := by
  obtain ⟨p,q⟩ := append_cost x y
  exact ⟨by rw [p,h.1,k.1],by rw [q,h.2.1,k.2.1],
    by simp only [List.mem_append,not_or]; exact ⟨h.2.2,k.2.2⟩⟩

theorem Bill.push {es : List Event} {n a : ℕ} (b : Bill es n a) (x : Bool) (l f : List Bool) :
    Bill (write x ⟨l,f⟩ :: es) (2+n) ((1-f.length)+a) := by
  obtain ⟨p,q,h⟩ := b
  cases f <;> simp [Bill,write,work,gain,p,q,h] <;> omega

theorem Bill.pop {es : List Event} {n a : ℕ} (b : Bill es n a) (x : Bool) :
    Bill (.pop x :: es) (2+n) a := by
  simp [Bill,work,gain,b.1,b.2.1,b.2.2]

theorem Bill.add {es : List Event} {n a : ℕ} (b : Bill es n a) (x y c : Bool) :
    Bill (.add x y c :: es) (5+n) a := by
  simp [Bill,work,gain,cell,b.1,b.2.1,b.2.2]

theorem Bill.seed {es : List Event} {n a : ℕ} (b : Bill es n a) (c : Bool) :
    Bill (.seed c :: es) (1+n) a := by
  simp [Bill,work,gain,b.1,b.2.1,b.2.2]

theorem testing (c : Bool) : Bill [.test c] 1 0 := by simp [Bill,work,gain]

theorem spent_once (x : Bool) (h : Head) :
    cells (putBit x h) = cells h + (1-h.free.length) := by
  simp only [cells,putBit,List.length_cons,List.length_tail]
  omega

theorem vacated (xs f : List Bool) (h : f.length ≤ xs.length) : vacate xs f = [] := by
  apply List.length_eq_zero_iff.mp
  rw [vacate_length]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.append_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.Bill.join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.Bill.adjust
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.Bill.push
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.Bill.pop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.Bill.add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.Bill.seed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.testing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.spent_once
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.vacated
