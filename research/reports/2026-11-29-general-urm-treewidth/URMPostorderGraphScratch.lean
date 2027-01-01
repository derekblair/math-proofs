import URMPostorderGraphPreparation

/-!
Explicit scratch release. Keep the two width-independent counts on
success, since a file of empty names carries no length information.
All other temporary stacks are popped before the next assignment.
-/
set_option autoImplicit false
namespace URMBitRun.Graph
open Links (Tape)
open Preparation (Saved File)

def Preparation.File.cells (x : File) :=
  x.clock+x.rows+2*x.input.length+x.count+2*x.dict.length

structure Ticket where
  gone : Tape
  z : Nat
  twin : Tape
  n : Nat
  free : List Bool
  side : Tape
  deriving DecidableEq

def Ticket.cells (a : Ticket) :=
  2*(a.gone.length+a.twin.length+a.side.length)+a.z+a.n+a.free.length

def ticketSize : Option Ticket → Nat
  | some t => t.cells
  | none => 0

namespace Scratch

structure Heap where
  arc : Nat
  node : Nat
  m : Nat
  n : Nat
  z : Nat
  gone : Tape
  twin : Tape
  free : List Bool
  deriving DecidableEq

def empty : Heap := ⟨0,0,0,0,0,[],[],[]⟩

/-- No stack length is inspected. One pop per transition. -/
def step : Heap → Option Heap
  | ⟨a+1,b,c,d,e,f,g,h⟩ => some ⟨a,b,c,d,e,f,g,h⟩
  | ⟨0,b+1,c,d,e,f,g,h⟩ => some ⟨0,b,c,d,e,f,g,h⟩
  | ⟨0,0,c+1,d,e,f,g,h⟩ => some ⟨0,0,c,d,e,f,g,h⟩
  | ⟨0,0,0,d+1,e,f,g,h⟩ => some ⟨0,0,0,d,e,f,g,h⟩
  | ⟨0,0,0,0,e+1,f,g,h⟩ => some ⟨0,0,0,0,e,f,g,h⟩
  | ⟨0,0,0,0,0,_::f,g,h⟩ => some ⟨0,0,0,0,0,f,g,h⟩
  | ⟨0,0,0,0,0,[],_::g,h⟩ => some ⟨0,0,0,0,0,[],g,h⟩
  | ⟨0,0,0,0,0,[],[],_::h⟩ => some ⟨0,0,0,0,0,[],[],h⟩
  | ⟨0,0,0,0,0,[],[],[]⟩ => none

def time (j : Heap) := j.arc+j.node+j.m+j.n+j.z+j.gone.length+j.twin.length+j.free.length
def cells (j : Heap) := time j + j.gone.length + j.twin.length

private theorem spec (j : Heap) :
    match step j with
    | some u => time j = time u+1 ∧ cells u ≤ cells j
    | none => j = empty ∧ time j = 0 := by
  fun_cases step j <;> simp [cells,time,empty] <;> omega

theorem pass (j : Heap) : Span step cells (cells j) j (time j) empty := by
  suffices ∀ n j b, time j = n → cells j ≤ b → Span step cells b j n empty from
    this _ _ _ rfl (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro j b eq le
    have h := spec j
    cases e : step j <;> rw [e] at h
    · rw [h.1] at le ⊢; exact .stop le
    · have := h.1; omega
  | succ n ih =>
    intro j b eq le
    have h := spec j
    cases e : step j <;> rw [e] at h
    · have := h.2; omega
    · exact .next le e (ih _ _ (Nat.succ.inj (h.1.symm.trans eq)) (Nat.le_trans h.2 le))

def ticket (a : Saved) (side : Tape) : Ticket :=
  ⟨a.base.gone,a.base.z,a.twin,a.n,a.base.free,side⟩

def result (a : Saved) (yes : Bool) (side : Tape) : Option Ticket :=
  if yes then some (ticket a side) else none

def trash (a : Saved) (arc node : Nat) (yes : Bool) : Heap :=
  if yes then ⟨arc,node,a.m,0,0,[],[],[]⟩
  else ⟨arc,node,a.m,a.n,a.base.z,a.base.gone,a.twin,a.base.free⟩

theorem partition (a : Saved) (p arc node : Nat) (yes : Bool) (side : Tape) :
    (a.file p).cells+2*a.base.choices.length+ticketSize (result a yes side)+
      cells (trash a arc node yes) ≤ a.cells+p+arc+node+2*side.length := by
  cases yes <;>
    simp only [result,trash,Bool.false_eq_true,ite_false,ite_true,File.cells,Saved.file,
      ticketSize,Ticket.cells,ticket,cells,time,Saved.cells,Preparation.Keep.cells,List.length_nil] <;> omega

theorem size (a : Saved) (arc node : Nat) (yes : Bool) :
    time (trash a arc node yes) ≤ a.cells+arc+node := by
  cases yes <;> simp [trash,time,Saved.cells,Preparation.Keep.cells] <;> omega

end Scratch
end URMBitRun.Graph

#print axioms URMBitRun.Graph.Scratch.step
#print axioms URMBitRun.Graph.Scratch.pass
#print axioms URMBitRun.Graph.Scratch.partition
#print axioms URMBitRun.Graph.Scratch.size
