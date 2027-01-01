import URMFusedRight
import URMAttachJoin

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open Linker Selector Returns
variable {w h n m : ℕ}

abbrev Outer (w h n m : ℕ) := List (Operand w h n m) × List Bool × Loaded

def nextLeft (v : Outer w h n m) :
    Operand w h n m × List (Operand w h n m) × Inner :=
  let x := Attach.readPort (v.1.headD (JobTape.blank w h n m))
  (x.value,v.1.tail,⟨v.2.1,[],⟨v.2.2.bank,v.2.2.cost+2+2*x.reads⟩⟩)

def leftSink (w h n m : ℕ) :
    Sink (Marks.Head.nested (Marks.Head.actions w n m)) (Outer w h n m) :=
  frame nextLeft (fun z => z.2.2) (fun z => batchSink (rightSink z.1))
    (fun z p => (z.2.1,rewind p))

theorem left_eq (x : Operand w h n m) (xs : List (Operand w h n m)) (ys : Entries w h n m)
    (g : List (List (Seed w n m))) (p : Loaded) (len : ys.length = g.length) :
    (leftSink w h n m).send (x::xs,Attach.ribbon ys,p) g =
      (xs,Attach.ribbon ys,⟨((unary ys g).map (Linker.Task.times x)).foldl jobStep p.bank,
        p.cost+2+2*argWidth w h n m+Attach.passCost ys g⟩) := by
  have eq (q : Loaded) := inner_eq x ys g [] q len
  simp only [leftSink,frame,nextLeft,List.headD,List.tail_cons,Attach.readPort_eq,
    batchSink,eq,List.reverse_nil,List.nil_append,List.length_nil,
    mul_zero,add_zero]

theorem outer_eq (xs : List (Operand w h n m)) (ys : Entries w h n m)
    (gs : List (List (List (Seed w n m)))) (p : Loaded) (len : xs.length = gs.length)
    (each : ∀ g ∈ gs, ys.length = g.length) :
    gs.foldl (leftSink w h n m).send (xs,Attach.ribbon ys,p) =
      ([],Attach.ribbon ys,⟨(binary (unpack xs) ys gs).foldl jobStep p.bank,
        p.cost+Attach.outerCost ys xs gs-2⟩) := by
  induction xs generalizing gs p with
  | nil =>
    cases gs with
    | nil => simp only [List.foldl_nil,Attach.outerCost,Nat.add_sub_cancel] <;> rfl
    | cons g gs => simp at len
  | cons x xs ih =>
    cases gs with
    | nil => simp at len
    | cons g gs =>
      have split : binary (unpack (x::xs)) ys (g::gs) =
          (unary ys g).map (Linker.Task.times x) ++ binary (unpack xs) ys gs := rfl
      have rest (q : Loaded) := ih gs q (Nat.succ.inj len)
        (fun y hy => each y (List.mem_cons_of_mem _ hy))
      rw [List.foldl_cons,left_eq x xs ys g _ (each g (by simp)),rest,split,
        List.foldl_append,Attach.outerCost]
      simp only [add_assoc]

def startJoin (xs : List (Operand w h n m)) (ys : Entries w h n m) (p : Loaded) :
    Outer w h n m :=
  let z := Attach.stage ys
  (xs,z.1,⟨p.bank,p.cost+z.2+2⟩)

def joinSink (xs : List (Operand w h n m)) (ys : Entries w h n m) :
    Sink (Marks.Head.nested (Marks.Head.nested (Marks.Head.actions w n m))) Loaded :=
  frame (startJoin xs ys) id (fun _ => batchSink (leftSink w h n m)) (fun _ v => v.2.2)

theorem join_eq (xs : List (Operand w h n m)) (ys : Entries w h n m)
    (gs : List (List (List (Seed w n m)))) (p : Loaded) (len : xs.length = gs.length)
    (each : ∀ g ∈ gs, ys.length = g.length) :
    (joinSink xs ys).send p gs =
      ⟨(binary (unpack xs) ys gs).foldl jobStep p.bank,p.cost+Attach.pairCost xs ys gs⟩ := by
  have eq (q : Loaded) := outer_eq xs ys gs q len each
  simp only [joinSink,frame,startJoin,Attach.stage_eq,id_eq,batchSink,
    eq,Attach.pairCost]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.left_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.outer_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.join_eq
