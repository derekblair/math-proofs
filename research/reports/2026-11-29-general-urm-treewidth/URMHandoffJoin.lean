import URMHandoffUnary
import URMHandoffRestore
import URMFusedJoin

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Selector
open Fused (Loaded Sink batchSink rightSink Inner)
variable {w h n m : ℕ}

abbrev PairState := List Bool × List Bool × Loaded

def enterLeft (w h n m : ℕ) (v : PairState) : Operand w h n m × List Bool × Inner :=
  let t : Sequential.Readout (Operand w h n m) := match v.1 with
    | true::s => Sequential.fetch (argLayout w h n m) s
    | _ => ⟨JobTape.blank w h n m,[],argWidth w h n m⟩
  (t.value,t.rest,⟨v.2.1,[],⟨v.2.2.bank,v.2.2.cost+2+2*t.reads⟩⟩)

def left (w h n m : ℕ) : Sink (Marks.Head.nested (Marks.Head.actions w n m)) PairState :=
  Fused.frame (enterLeft w h n m) (fun z => z.2.2) (fun z => batchSink (rightSink z.1))
    (fun z p => (z.2.1,Fused.rewind p))

def flattenOuter (v : Fused.Outer w h n m) : PairState := (packed v.1,v.2)

theorem left_eq (v : Fused.Outer w h n m) (gs : List (List (Seed w n m))) :
    flattenOuter ((Fused.leftSink w h n m).send v gs) =
      (left w h n m).send (flattenOuter v) gs := by
  obtain ⟨xs,t,p⟩ := v
  cases xs <;>
    simp only [flattenOuter,Fused.leftSink,Fused.nextLeft,left,enterLeft,Fused.frame,packed,
      List.headD,List.tail,List.tail_cons,Attach.readPort_eq,Sequential.fetch_record]

def beginJoin (w h n m : ℕ) (l r : List Bool) (p : Loaded) : PairState :=
  let z := stage w h n m r
  (l,z.1,⟨p.bank,p.cost+z.2+2⟩)

def pair (w h n m : ℕ) (l r : List Bool) :
    Sink (Marks.Head.nested (Marks.Head.nested (Marks.Head.actions w n m))) Loaded :=
  Fused.frame (beginJoin w h n m l r) id (fun _ => batchSink (left w h n m)) (fun _ v => v.2.2)

theorem pair_eq (xs : List (Operand w h n m)) (r : List Bool) :
    (pair w h n m (packed xs) r).send =
      (Fused.joinSink xs (IndexTape.drain w h n m r).rows).send := by
  funext p gs
  let ys := (IndexTape.drain w h n m r).rows
  have eq := fold_view (Fused.leftSink w h n m).send (left w h n m).send
    flattenOuter left_eq gs (Fused.startJoin xs ys p)
  have start : beginJoin w h n m (packed xs) r p = flattenOuter (Fused.startJoin xs ys p) := by
    simp only [beginJoin,stage_eq,flattenOuter,Fused.startJoin,ys]
  simp only [pair,Fused.joinSink,Fused.frame,id_eq,batchSink,start]
  exact congrArg (fun v : PairState => v.2.2) eq.symm

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.left_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.pair_eq
