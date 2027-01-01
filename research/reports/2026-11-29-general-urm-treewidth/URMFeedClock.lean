import URMFeedStride

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Memory.Frame (marks marks_succ rev_marks)
open KeyBits (tag)

/-- The first reversed stop is followed by precisely the edge marks.
The next stop separates them from the untouched first dimension. -/
theorem reverse_header (n m : ℕ) :
    (headBits n m).reverse = false :: tag m (marks n) := by
  have form (j : ℕ) : tag j [] = marks j ++ [false] := by
    induction j with
    | zero => rfl
    | succ j ih => rw [tag,ih,marks_succ,List.cons_append]
  rw [headBits,List.reverse_append,← append_tag m (marks n)]
  simp only [form,List.reverse_append,rev_marks,List.reverse_singleton,
    List.singleton_append,List.cons_append,List.append_assoc]

structure RowClockRun where
  bag : Head
  width : Head
  header : Head
  result : Head
  work : ℕ

/-- Count bag positions without testing their values. Park the leading
stop of the reversed header in control while the edge loop runs.
No numeric dimension or random access is used to schedule either scan. -/
def rowClockRun (a d h : Head) : RowClockRun :=
  let l := Stride.walk false a.live a.free [] d [] 0
  match getBit h with
  | none => ⟨l.source,l.width,h,⟨l.out,[]⟩,l.work+1⟩
  | some (x,s) =>
    let r := Stride.walk true s.live s.free [] l.width l.out (l.work+3)
    ⟨l.source,r.width,putBit x r.source,⟨r.out,[]⟩,r.work+2⟩

def rowClock (a d h : Head) : Head × ℕ :=
  let z := rowClockRun a d h
  (z.result,z.work)

variable {b w : ℕ} (a d : Head) (ha : a.live.length = b) (hd : d.live.length = w)
    (n m : ℕ) (g : List Bool)

include ha hd in
/-- Recovery includes every free cell. The exact price is independent
of the untouched dimension and of all three stale suffixes. -/
theorem rowClockRun_eq :
    let h : Head := ⟨(headBits (n+1) m).reverse,g⟩
    rowClockRun a d h =
      ⟨a,d,h,timer (b*(2+w)+m*(1+3*w)),b*(23*w+21)+m*(69*w+27)+14⟩ := by
  have left : Stride.walk false a.live a.free [] d [] 0 =
      ⟨a,d,marks (b*(2+w)),b*(23*w+21)+2⟩ := by
    simpa only [ha,hd,List.nil_append,List.reverse_nil,List.length_nil,mul_zero,
      zero_add,add_zero] using Stride.bag_walk a.live a.free [] d 0 0
  have right := Stride.edge_walk m (marks (n+1)) (false::g) [] d (b*(2+w))
    (b*(23*w+21)+2+3)
  simp only [hd,List.nil_append,List.reverse_nil,List.length_nil,mul_zero,add_zero] at right
  rw [Nat.add_comm (m*(1+3*w)) (b*(2+w))] at right
  simp only [rowClockRun,left,reverse_header,getBit,right,putBit,List.tail_cons,timer]
  congr 1 <;> omega

include ha hd in
theorem rowClock_eq :
    let z := rowClock a d ⟨(headBits (n+1) m).reverse,g⟩
    z.1 = timer (b*(2+w)+m*(1+3*w)) ∧ z.2 ≤ 64*(b*(2+w)+m*(1+3*w)+1) := by
  simp only [rowClock,rowClockRun_eq a d ha hd n m g]
  have bag := Nat.mul_le_mul_left b (show 23*w+21 ≤ 64*(2+w) by omega)
  have edge := Nat.mul_le_mul_left m (show 69*w+27 ≤ 64*(1+3*w) by omega)
  rw [mul_left_comm b 64] at bag
  rw [mul_left_comm m 64] at edge
  exact ⟨rfl,by omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.reverse_header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.rowClockRun_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.rowClock_eq
