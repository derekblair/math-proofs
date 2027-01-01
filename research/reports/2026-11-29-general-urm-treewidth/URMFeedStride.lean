import URMFeedRestore

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Stride
open Stream.Returns (Head)
open Sequential.Serial.Ribbon hiding inspect
open Sequential.Serial.Memory.Frame (marks marks_succ rev_marks)
open KeyBits (tag)

/-- Copy the width as marks and turn the copy onto the growing output.
The kept head, including its stale cells, supplies the next pass. -/
def stamp (d : Head) (t : List Bool) : Head × List Bool × ℕ :=
  let u := clock d
  let v := Spindle.ForkStep.Turn.transfer u.made ⟨t,[]⟩
  (u.kept,v.dst.live,u.work+v.work)

theorem stamp_eq (d : Head) (i : ℕ) :
    stamp d (marks i) = (d,marks (d.live.length+i),23*d.live.length+4) := by
  have join (j : ℕ) : marks j ++ marks i = marks (j+i) := by
    induction j with
    | zero => rw [zero_add] <;> rfl
    | succ j ih => rw [marks_succ,List.cons_append,ih,Nat.succ_add,marks_succ]
  obtain ⟨kept,made,paid⟩ := clock_eq d
  obtain ⟨_,dst,fee,_⟩ := Spindle.turn_eq (clock d).made ⟨marks i,[]⟩
  have size : (marks d.live.length).length = d.live.length := List.length_replicate
  simp only [stamp,Spindle.ForkStep.Turn.transfer_eq,kept,paid,dst,fee,made,rev_marks,join,size]
  congr 1 <;> congr 1 <;> omega

/-- Two mask bits and one rank for a bag position. -/
def bag (d : Head) (t : List Bool) : Head × List Bool × ℕ :=
  let x := stamp d t
  (x.1,true::true::x.2.1,x.2.2+4)

/-- Two endpoint words, an activity bit and a rank for an edge. -/
def edge (d : Head) (t : List Bool) : Head × List Bool × ℕ :=
  let x := stamp d t
  let y := stamp x.1 x.2.1
  let z := stamp y.1 y.2.1
  (z.1,true::z.2.1,x.2.2+y.2.2+z.2.2+2)

theorem bag_eq (d : Head) (i : ℕ) :
    bag d (marks i) = (d,marks (2+d.live.length+i),23*d.live.length+8) := by
  rw [show 2+d.live.length+i = d.live.length+i+1+1 by omega]
  simp only [bag,stamp_eq,marks_succ] <;> rfl

theorem edge_eq (d : Head) (i : ℕ) :
    edge d (marks i) = (d,marks (1+3*d.live.length+i),69*d.live.length+14) := by
  rw [show 1+3*d.live.length+i = d.live.length+(d.live.length+(d.live.length+i))+1 by omega]
  simp only [edge,stamp_eq,marks_succ]
  congr 1 <;> congr 1 <;> omega

structure Pass where
  source : Head
  width : Head
  out : List Bool
  work : ℕ

def rewind (k : List Bool) (s d : Head) (t : List Bool) (p : ℕ) : Pass :=
  let z := Spindle.ForkStep.Turn.transfer ⟨k,[]⟩ s
  ⟨z.dst,d,t,p+z.work⟩

theorem rewind_eq (k xs f : List Bool) (d : Head) (t : List Bool) (p : ℕ) :
    rewind k ⟨xs,k ++ f⟩ d t p = ⟨⟨k.reverse ++ xs,f⟩,d,t,p+(5*k.length+1)⟩ := by
  have fee := (Spindle.turn_eq ⟨k,[]⟩ ⟨xs,k ++ f⟩).2.2.1
  simp only [rewind,Spindle.ForkStep.Turn.transfer_eq,Spindle.turn_back,fee]

/-- The bag scan takes every cell. The edge scan stops at a zero,
charging a pop, test and push to leave that delimiter in place.
Each continuing step pays for the pop, branch and save before
issuing the fixed number of width scans. -/
def walk : Bool → List Bool → List Bool → List Bool → Head → List Bool → ℕ → Pass
  | _, [], f, k, d, t, p => rewind k ⟨[],f⟩ d t (p+1)
  | true, false::xs, f, k, d, t, p => rewind k ⟨false::xs,f⟩ d t (p+6)
  | true, true::xs, f, k, d, t, p =>
    let u := edge d t
    walk true xs (true::f) (true::k) u.1 u.2.1 (p+u.2.2+8)
  | false, x::xs, f, k, d, t, p =>
    let u := bag d t
    walk false xs (x::f) (x::k) u.1 u.2.1 (p+u.2.2+8)

theorem bag_walk (xs f k : List Bool) (d : Head) (i p : ℕ) :
    walk false xs (k ++ f) k d (marks i) p =
      ⟨⟨k.reverse ++ xs,f⟩,d,marks (xs.length*(2+d.live.length)+i),
        p+xs.length*(23*d.live.length+21)+5*k.length+2⟩ := by
  induction xs generalizing k i p with
  | nil =>
    simp only [walk,rewind_eq,List.length_nil,zero_mul,zero_add]
    congr 1 <;> omega
  | cons x xs ih =>
    have h := ih (x::k) (2+d.live.length+i) (p+(23*d.live.length+8)+8)
    simp only [List.cons_append] at h
    simp only [walk,bag_eq,h,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.succ_mul]
    congr 1 <;> first | omega | exact congrArg marks (by omega)

theorem edge_walk (m : ℕ) (xs f k : List Bool) (d : Head) (i p : ℕ) :
    walk true (tag m xs) (k ++ f) k d (marks i) p =
      ⟨⟨k.reverse ++ tag m xs,f⟩,d,marks (m*(1+3*d.live.length)+i),
        p+m*(69*d.live.length+27)+5*k.length+7⟩ := by
  induction m generalizing k i p with
  | zero =>
    simp only [tag,walk,rewind_eq,zero_mul,zero_add]
    congr 1 <;> omega
  | succ m ih =>
    have h := ih (true::k) (1+3*d.live.length+i) (p+(69*d.live.length+14)+8)
    simp only [List.cons_append] at h
    simp only [tag,walk,edge_eq,h,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.succ_mul]
    congr 1 <;> first | omega | exact congrArg marks (by omega)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Stride
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Stride.stamp_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Stride.bag_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Stride.edge_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Stride.rewind_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Stride.bag_walk
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Stride.edge_walk
