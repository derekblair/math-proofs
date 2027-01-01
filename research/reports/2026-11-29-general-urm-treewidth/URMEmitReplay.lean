import URMEmitProgram

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks marks_succ)

open KeyBits
variable {b n k m j : ℕ} (p : Canon.Pins b n m) (q : Canon.Pins b k j)

structure Report where
  pc : Phase
  ok : Bool
  actions : ℕ
  work : ℕ
  gates : ℕ

def report (s : Frame) : Report := ⟨s.pc,s.ok,s.actions,s.work,s.gates⟩

theorem replay (xs : List (Fin b)) (t : Head) (g f h u v : List Bool)
    (x y o : Bool) (a w c : ℕ) :
    report (run (reading xs.length t g
      ⟨xs.map (fun i => p.1 i 0),f⟩ ⟨xs.map (fun i => q.1 i 0),h⟩
      ⟨xs.map (fun i => p.2.1 i 0),u⟩ ⟨xs.map (fun i => q.2.1 i 0),v⟩ x y o a w c)) =
      ⟨.done,o && (checkAll (compatibleBits p q) xs).value,
        a+21*xs.length+1,w+53*xs.length+1,c+(checkAll (compatibleBits p q) xs).gates⟩ := by
  induction xs generalizing g f h u v x y o a w c with
  | nil =>
    rw [run_after _ 1]
    change report (run ⟨.done,t,⟨[],g⟩,⟨[],f⟩,⟨[],h⟩,⟨[],u⟩,⟨[],v⟩,x,y,o,a+1,w+1,c⟩) = _
    rw [run,dif_pos (show Phase.done = Phase.done from rfl)] <;> cases o <;> rfl
  | cons i xs ih =>
    rw [run_after _ 21]
    simp only [List.length_cons,List.map_cons,read_row,ih,checkAll,compatibleBits,
      Bool.and_assoc,Nat.mul_succ]
    congr 1 <;> omega

/-- Ordered mask heads are the input boundary. No row sequence or
program is supplied to the machine. -/
def entry :=
  let xs := indices b
  building b 0
    ⟨xs.map (fun i => p.1 i 0),[]⟩ ⟨xs.map (fun i => q.1 i 0),[]⟩
    ⟨xs.map (fun i => p.2.1 i 0),[]⟩ ⟨xs.map (fun i => q.2.1 i 0),[]⟩

theorem spec :
    report (run (entry p q)) =
      ⟨.done,(checkAll (compatibleBits p q) (indices b)).value,34*b+2,80*b+2,b*5⟩ := by
  have len : (indices b).length = b := by rw [indices,List.length_ofFn]
  have h := replay p q (indices b) ⟨[],marks b⟩ [] [] [] [] [] false false true
    (13*b+1) (27*b+1) 0
  rw [len,Bool.true_and,compatibleBits_gates] at h
  simp only [entry,generation,zero_add,ready]
  rw [h]
  congr 1 <;> omega

theorem room (i : ℕ) : space (after i (entry p q)) ≤ 17*b := by
  refine (peak _ _).trans ?_
  simp only [budget,space,entry,building,cells,marks,tape,pending,List.length_nil,
    List.length_replicate,List.length_map,indices,List.length_ofFn]
  omega

def compatible : Output Bool :=
  let z := run (entry p q)
  ⟨z.ok,z.gates⟩

theorem compatible_eq :
    compatible p q = checkAll (compatibleBits p q) (indices b) := by
  have ok := congrArg Report.ok (spec p q)
  have price := congrArg Report.gates (spec p q)
  change (run (entry p q)).ok = (checkAll (compatibleBits p q) (indices b)).value at ok
  change (run (entry p q)).gates = b*5 at price
  change Output.mk (run (entry p q)).ok (run (entry p q)).gates = _
  rw [ok,price,← compatibleBits_gates p q] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.replay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.compatible_eq
