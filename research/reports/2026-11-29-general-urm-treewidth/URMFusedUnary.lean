import URMFusedSeeds

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open Linker Selector Returns
variable {w h n m : ℕ}

/-- Only the child and the two job stacks survive between groups.
The default operand is unreachable under the group count invariant. -/
abbrev Single (w h n m : ℕ) := Entries w h n m × Loaded

def nextChild (v : Single w h n m) : Operand w h n m × Single w h n m :=
  let x := (v.1.headD ([],JobTape.blank w h n m)).2
  let y := Attach.readPort x
  (y.value,v.1.tail,⟨v.2.bank,v.2.cost+2+2*y.reads⟩)

def childSink (w h n m : ℕ) :
    Sink (Marks.Head.actions w n m) (Single w h n m) :=
  frame nextChild (fun z => z.2.2) (fun z => seedSink (Linker.Task.times z.1))
    (fun z p => (z.2.1,p))

theorem child_eq (x : List Bool × Operand w h n m) (xs : Entries w h n m)
    (g : List (Seed w n m)) (p : Loaded) :
    (childSink w h n m).send (x::xs,p) g =
      (xs,⟨((g.map (startTask h)).map (Linker.Task.times x.2)).foldl jobStep p.bank,
        p.cost+2+2*argWidth w h n m+Attach.seedCost g⟩) := by
  simp only [childSink,frame,nextChild,List.headD,List.tail_cons,Attach.readPort_eq,seed_eq]

theorem children_eq (xs : Entries w h n m) (gs : List (List (Seed w n m)))
    (p : Loaded) (len : xs.length = gs.length) :
    gs.foldl (childSink w h n m).send (xs,p) =
      ([],⟨(unary xs gs).foldl jobStep p.bank,p.cost+Attach.singleCost xs gs-2⟩) := by
  induction xs generalizing gs p with
  | nil =>
    cases gs with
    | nil => simp only [List.foldl_nil,Attach.singleCost,Nat.add_sub_cancel] <;> rfl
    | cons g gs => simp at len
  | cons x xs ih =>
    cases gs with
    | nil => simp at len
    | cons g gs =>
      have split : unary (x::xs) (g::gs) =
          (g.map (startTask h)).map (Linker.Task.times x.2) ++ unary xs gs := rfl
      rw [List.foldl_cons,child_eq,ih gs _ (Nat.succ.inj len),split,List.foldl_append,
        Attach.singleCost]
      simp only [add_assoc]

def unarySink (xs : Entries w h n m) :
    Sink (Marks.Head.nested (Marks.Head.actions w n m)) Loaded :=
  frame (fun p : Loaded => (xs,(⟨p.bank,p.cost+2⟩ : Loaded))) id
    (fun _ => batchSink (childSink w h n m)) (fun _ v => v.2)

theorem unary_eq (xs : Entries w h n m) (gs : List (List (Seed w n m)))
    (p : Loaded) (len : xs.length = gs.length) :
    (unarySink xs).send p gs =
      ⟨(unary xs gs).foldl jobStep p.bank,p.cost+Attach.singleCost xs gs⟩ := by
  have eq (q : Loaded) := children_eq xs gs q len
  simp only [unarySink,frame,id_eq,batchSink,eq]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.child_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.children_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.unary_eq
