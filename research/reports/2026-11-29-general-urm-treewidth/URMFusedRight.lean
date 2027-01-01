import URMFusedSeeds
import URMAttachScan

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open Linker Selector Returns
open Sequential (record fetch_record)
variable {w h n m : ℕ}

/-- The unread part of the right tape, the part moved to scratch,
and the current pair of job stacks. -/
structure Inner where
  rest : List Bool
  held : List Bool
  work : Loaded

def nextRight (w h n m : ℕ) (v : Inner) : Operand w h n m × Inner :=
  let y := Sequential.fetch (argLayout w h n m) v.rest.tail
  let z := TableTape.shiftBits (record (argLayout w h n m) y.value)
    (v.rest.headD false::v.held) 0
  (y.value,⟨y.rest,z.1,⟨v.work.bank,v.work.cost+6+2*y.reads+2*z.2⟩⟩)

def rightSink (x : Operand w h n m) : Sink (Marks.Head.actions w n m) Inner :=
  frame (nextRight w h n m) (fun z => z.2.work)
    (fun z => seedSink (fun j => Linker.Task.times x (.times z.1 j)))
    (fun z p => ⟨z.2.rest,z.2.held,p⟩)

theorem right_eq (x : Operand w h n m) (y : List Bool × Operand w h n m)
    (ys : Entries w h n m) (g : List (Seed w n m)) (held : List Bool) (p : Loaded) :
    (rightSink x).send ⟨Attach.ribbon (y::ys),held,p⟩ g =
      ⟨Attach.ribbon ys,(record (argLayout w h n m) y.2).reverse ++ (true::held),
        ⟨((g.map (startTask h)).map (fun j => Linker.Task.times x (.times y.2 j))).foldl
          jobStep p.bank,p.cost+6+2*argWidth w h n m+2*argWidth w h n m+Attach.seedCost g⟩⟩ := by
  simp only [rightSink,frame,nextRight,Attach.ribbon,List.tail_cons,List.headD,fetch_record,
    TableTape.shiftBits_eq,zero_add,IndexTape.word_length,seed_eq]

def rewind (v : Inner) : List Bool × Loaded :=
  let z := TableTape.shiftBits v.held v.rest 0
  (z.1,⟨v.work.bank,v.work.cost+3+5*z.2⟩)

/-- All right operands, including those with no seeds, are read
once. Every moved bit is restored before the next left load. -/
theorem inner_eq (x : Operand w h n m) (ys : Entries w h n m)
    (gs : List (List (Seed w n m))) (held : List Bool) (p : Loaded)
    (len : ys.length = gs.length) :
    rewind (gs.foldl (rightSink x).send ⟨Attach.ribbon ys,held,p⟩) =
      (held.reverse ++ Attach.ribbon ys,
        ⟨((unary ys gs).map (Linker.Task.times x)).foldl jobStep p.bank,
          p.cost+5*held.length+Attach.passCost ys gs⟩) := by
  induction ys generalizing gs held p with
  | nil =>
    cases gs with
    | nil =>
      change rewind ⟨[],held,p⟩ = (held.reverse ++ [],⟨p.bank,p.cost+5*held.length+3⟩)
      simp only [rewind,TableTape.shiftBits_eq,zero_add,add_right_comm p.cost 3]
    | cons g gs => simp at len
  | cons y ys ih =>
    cases gs with
    | nil => simp at len
    | cons g gs =>
      have split : unary (y::ys) (g::gs) =
          (g.map (startTask h)).map (Linker.Task.times y.2) ++ unary ys gs := rfl
      rw [List.foldl_cons,right_eq,ih gs _ _ (Nat.succ.inj len)]
      simp only [split,List.map_append,List.foldl_append,List.map_map,Function.comp_def,
        List.reverse_append,List.reverse_cons,List.reverse_reverse,List.append_assoc,
        List.cons_append,List.nil_append,List.length_append,List.length_reverse,
        List.length_cons,IndexTape.word_length,Attach.passCost,Attach.ribbon]
      congr 1 <;> congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.right_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.inner_eq
