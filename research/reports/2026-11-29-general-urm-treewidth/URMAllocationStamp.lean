import URMAllocationTree
import URMStreamReturnTape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp
open Forest.Stream.Returns (Head putBit)

/-- Specification of a prefix written on a possibly dirty destination. -/
def placed (xs : List Bool) (h : Head) : Head := ⟨xs ++ h.live,h.free.drop xs.length⟩

theorem put_eq (x : Bool) (xs : List Bool) (h : Head) :
    putBit x (placed xs h) = placed (x::xs) h := by
  simp only [putBit,placed,List.cons_append,List.tail_drop,List.length_cons]

theorem placed_one (x : Bool) (h : Head) : putBit x h = placed [x] h := by
  simp only [putBit,placed,List.cons_append,List.nil_append,List.length_cons,
    List.length_nil,zero_add,List.drop_one]

theorem placed_append (xs ys : List Bool) (h : Head) :
    placed xs (placed ys h) = placed (xs ++ ys) h := by
  simp only [placed,List.append_assoc,List.drop_drop,List.length_append,
    add_comm ys.length xs.length]

structure Read where
  source : Head
  dest : Head
  cost : ℕ

/-- On a miss write one unary mark immediately. Count two units
for a pop, two tests per address bit and one final stop test.
The all-zero and exhausted inputs retain the original fallback. -/
def probe : List Bool → List Bool → Head → ℕ → Read
  | [], f, h, p => ⟨⟨[],f⟩,h,p+1⟩
  | true::xs, f, h, p => ⟨⟨xs,true::f⟩,h,p+5⟩
  | false::xs, f, h, p => probe xs (false::f) (putBit true h) (p+6)

def stamp {b : ℕ} (a : Bus b) (f : List Bool) (h : Head) :=
  probe (List.ofFn a) f (putBit false h) 2

def misses : List Bool → ℕ
  | false::xs => misses xs + 1
  | _ => 0

def seen : List Bool → ℕ
  | [] => 0
  | true::_ => 1
  | false::xs => seen xs + 1

theorem probe_eq (xs f : List Bool) (h : Head) (p : ℕ) :
    let r := probe xs f h p
    r.source.live.length + r.source.free.length = xs.length + f.length ∧
    r.dest = placed (List.replicate (misses xs) true) h ∧
    r.cost = p + 4*seen xs + 2*misses xs + 1 := by
  induction xs generalizing f h p with
  | nil => simp [probe,misses,seen,placed]
  | cons x xs ih =>
    cases x with
    | true =>
      simp only [probe,misses,seen,List.length_cons,List.replicate_zero,placed,List.nil_append,
        List.length_nil,List.drop_zero]
      exact ⟨by omega,rfl,by omega⟩
    | false =>
      obtain ⟨src,dst,fee⟩ := ih (false::f) (putBit true h) (p+6)
      simp only [probe,misses,seen,List.length_cons] at src ⊢
      refine ⟨by omega,?_,by omega⟩
      rw [dst,placed_one,placed_append,List.replicate_succ']

theorem tag_eq (b : ℕ) (a : Bus b) (xs : List Bool) :
    putSlot b a xs =
      ((List.replicate (misses (List.ofFn a)) true ++ [false]) ++ xs,seen (List.ofFn a)) := by
  induction b with
  | zero => simp [putSlot,misses,seen]
  | succ b ih =>
    rw [putSlot,List.ofFn_succ]
    cases h : a 0 <;>
      simp only [h,Bool.false_eq_true,if_false,if_pos (rfl : true = true),ih,misses,seen,List.replicate_succ,
        List.replicate_zero,List.cons_append,List.nil_append]

theorem stamp_eq {b : ℕ} (a : Bus b) (f : List Bool) (h : Head) :
    let z := putSlot b a []
    let r := stamp a f h
    r.source.live.length + r.source.free.length = b + f.length ∧
    r.dest = placed z.1 h ∧ r.cost = 4*z.2+2*z.1.length+1 := by
  obtain ⟨src,dst,fee⟩ := probe_eq (List.ofFn a) f (putBit false h) 2
  simp only [List.length_ofFn] at src
  simp only [stamp,tag_eq,List.append_nil,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  refine ⟨src,?_,by omega⟩
  rw [dst,placed_one,placed_append]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.put_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.placed_one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.placed_append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.probe_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.tag_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.stamp_eq
