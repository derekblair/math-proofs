import URMHandoffPop
import URMFusedUnary

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Selector
open Fused (Loaded Sink seedSink batchSink)
variable {w h n m : ℕ}

def readChild (w h n m : ℕ) : List Bool → Operand w h n m × List Bool
  | true::s =>
    let p := pop w h n m s
    (p.arg,p.rest)
  | _ => (JobTape.blank w h n m,[])

def child (w h n m : ℕ) : Sink (Marks.Head.actions w n m) (List Bool × Loaded) :=
  Fused.frame (fun v : List Bool × Loaded => (readChild w h n m v.1,v.2))
    (fun z => (⟨z.2.bank,z.2.cost+2+2*argWidth w h n m⟩ : Loaded))
    (fun z => seedSink (Linker.Task.times z.1.1)) (fun z p => (z.1.2,p))

def view (w h n m : ℕ) (v : List Bool × Loaded) : Fused.Single w h n m :=
  ((IndexTape.drain w h n m v.1).rows,v.2)

theorem child_eq (h : ℕ) (v : List Bool × Loaded) (g : List (Seed w n m)) :
    view w h n m ((child w h n m).send v g) = (Fused.childSink w h n m).send (view w h n m v) g := by
  obtain ⟨s,p⟩ := v
  rcases s with _ | ⟨b,s⟩
  · simp only [view,child,Fused.frame,readChild,IndexTape.drain,Fused.childSink,Fused.nextChild,
      List.headD,List.tail,Attach.readPort_eq]
  cases b
  · simp only [view,child,Fused.frame,readChild,IndexTape.drain,Fused.childSink,Fused.nextChild,
      List.headD,List.tail,Attach.readPort_eq]
  · simp only [view,child,Fused.frame,readChild,drain_cons,Fused.childSink,Fused.nextChild,
      List.headD,List.tail_cons,Attach.readPort_eq]

theorem fold_view {α β γ : Type} (f : α → γ → α) (g : β → γ → β) (v : α → β)
    (eq : ∀ a x, v (f a x) = g (v a) x) (xs : List γ) (a : α) :
    v (xs.foldl f a) = xs.foldl g (v a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,eq,List.foldl_cons]

def single (w h n m : ℕ) (s : List Bool) :
    Sink (Marks.Head.nested (Marks.Head.actions w n m)) Loaded :=
  Fused.frame (fun p : Loaded => (s,(⟨p.bank,p.cost+2⟩ : Loaded))) id
    (fun _ => batchSink (child w h n m)) (fun _ v => v.2)

theorem single_eq (w h n m : ℕ) (s : List Bool) :
    (single w h n m s).send = (Fused.unarySink (IndexTape.drain w h n m s).rows).send := by
  funext p gs
  have eq := fold_view (child w h n m).send (Fused.childSink w h n m).send
    (view w h n m) (child_eq (w := w) (n := n) (m := m) h) gs
    (s,⟨p.bank,p.cost+2⟩)
  exact congrArg Prod.snd eq

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.child_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.fold_view
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.single_eq
