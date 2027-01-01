import URMPostorderGraphScratch

/-!
One admissible assignment, from the dictionary and two endpoint
columns up to a clean return. Only the bit tapes, including data
at return sites, are priced inside the residual machine.
-/
set_option autoImplicit false
namespace URMBitRun.Graph
open Links (Tape)
open Preparation (Saved File)
open Terminals (Stack)
open Reply (ids)
variable {p w k r q : Nat} {U : List (BitVec p)} {s : Stack}

theorem Segment.ofRun {α : Type} {f : α → Option α} {P : α → Prop} {a b : α} {n : Nat}
    (run : Run f a n b) (h : ∀ {i x}, Run f a i x → P x) : Segment f P a n b := by
  induction run with
  | nil => exact .nil _
  | next e _ ih => exact .next (h (.nil _)) e (ih fun u => h (.next e u))

namespace Attempt

inductive State where
  | prep (x : Preparation.State)
  | cut (a : Saved) (p arc bank : Nat) (x : Client.Machine)
  | clear (x : File) (s : Stack) (r : Nat) (o : Option Ticket) (j : Scratch.Heap)
  | done (x : File) (s : Stack) (r : Nat) (o : Option Ticket)

def step : State → Option State
  | .prep x => match Preparation.step x with
    | some y => some (.prep y)
    | none => match x with
      | .copy a c (.done arc bits bank budget) =>
        some (.cut a c.clock arc bank (.ready c.node (.round bits c.source c.sink budget)))
      | _ => none
  | .cut a p arc r x => match Residual.step x with
    | some y => some (.cut a p arc r y)
    | none => match x with
      | .ready node (.done yes side) =>
        some (.clear (a.file p) a.base.choices r (Scratch.result a yes side)
          (Scratch.trash a arc node yes))
      | _ => none
  | .clear x s r o j => match Scratch.step j with
    | some y => some (.clear x s r o y)
    | none => some (.done x s r o)
  | .done .. => none

def held (x : File) (s : Stack) (r : Nat) (o : Option Ticket) :=
  x.cells+2*s.length+r+ticketSize o

def Fits (b : Nat) : State → Prop
  | .prep x => Preparation.cells x+3 ≤ b
  | .cut a p arc r x => ∃ n, a.cells+p+arc+r+2*n+3 ≤ b ∧ Residual.Stored n x
  | .clear x s r o j => held x s r o+Scratch.cells j+3 ≤ b
  | .done x s r o => held x s r o+3 ≤ b

def reserve (p d k : Nat) :=
  Residual.data p (URMSeparator.VertexCut.limit d k) k + 2*Client.budget p d k

def space (p m d k : Nat) := Preparation.space p m d k + 2*reserve p d k + 3
def time (p m d k : Nat) :=
  Preparation.time p m d k + Client.budget p d k + Preparation.space p m d k + 3

def receipt (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (s : Stack) (r : Nat) :=
  Scratch.ticket (Preparation.retained es U q s) (Client.side es U q s r)

def result (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (s : Stack) (r : Nat) :=
  if Client.oracle es U q s r then some (receipt es U q s r) else none

private theorem length {n c : Nat} {yes : Bool} {t : Tape}
    (h : Residual.Stored n (.ready c (.done yes t))) : t.length ≤ n := by
  cases h with
  | ready d l b =>
    cases b with
    | done a => omega

private theorem returned (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (s : Stack) (r : Nat) :
    (Preparation.retained es U q s).cells + p + Copies.width p + r + (p+2) ≤
      Preparation.cells (Preparation.finish es U q s r) := by
  simp only [Preparation.cells,Preparation.finish,Preparation.Keys.cells,Preparation.keys,
    Bridges.Clocks.finish,Capacity.cells]
  omega

set_option maxHeartbeats 1200000 in
theorem pass (es : List (Row p w)) (nd : (ids U).Nodup)
    (len : s.length = (U.take q).length) (le : r ≤ k) :
    let x := Preparation.file es U
    let b := space p es.length U.length k
    let o := result es U q s r
    ∃ n ≤ time p es.length U.length k,
      Segment step (Fits b) (.prep (Preparation.start x s r)) n (.done x s r o) ∧
      held x s r o+3 ≤ b := by
  let x := Preparation.file es U
  let b := space p es.length U.length k
  let a := Preparation.retained es U q s
  let arc := Copies.width p
  let yes := Client.oracle es U q s r
  let tape := Client.side es U q s r
  let o := result es U q s r
  let j := Scratch.trash a arc (p+2) yes
  let D := reserve p U.length k
  let B := Preparation.space p es.length U.length k
  obtain ⟨m,mc,h⟩ := Preparation.pass es nd len le
  have heap : a.cells+p+arc+r+(p+2) ≤ B :=
    Nat.le_trans (returned es U q s r) (h.bound h.run (Nat.le_refl _))
  have hh : Preparation.space p es.length U.length k+2*D+3 = b := rfl
  have u := Segment.stage (g := step) (Q := Fits b) h State.prep
    (by intro y e; rw [Fits]; omega)
    (by intro x y e; simp only [step,e])
    (z := .cut a p arc r (Client.prepare es U q s r)) rfl
  obtain ⟨_,n,nc,run⟩ := Reply.cut es r nd len
  have upper := Nat.le_trans nc (Client.bound es U q s le)
  have v : Segment Residual.step (Residual.Stored D) (Client.prepare es U q s r)
      n (.ready (p+2) (.done yes tape)) :=
    Segment.ofRun run fun t => Client.storage nd len le t
  have v₁ := v.embed (g := step) (Q := Fits b) (State.cut a p arc r)
    (by intro y e; exact ⟨D,by unfold b space; unfold B at heap; unfold D; omega,e⟩)
    (by intro x y e; simp only [step,e])
  have saved : Residual.Stored D (.ready (p+2) (.done yes tape)) :=
    Client.storage nd len le run
  have ok : Fits b (.cut a p arc r (.ready (p+2) (.done yes tape))) :=
    ⟨D,by unfold b space; unfold B at heap; unfold D; omega,saved⟩
  have size : held x s r o + Scratch.cells j + 3 ≤ b := by
    have t : x.cells+2*s.length+ticketSize o+Scratch.cells j ≤
        a.cells+p+arc+(p+2)+2*tape.length := Scratch.partition a p arc (p+2) yes tape
    have l := length saved
    change _ ≤ B+2*D+3
    unfold held
    omega
  have clear := Segment.stage (g := step) (Q := Fits b) (Scratch.pass j) (State.clear x s r o)
    (by intro y e; rw [Fits]; omega)
    (by intro x y e; simp only [step,e])
    (z := .done x s r o) rfl
  have cost : Scratch.time j ≤ B := Nat.le_trans (Scratch.size a arc (p+2) yes) (by omega)
  refine ⟨_,?_,u.append (v₁.append (.next ok rfl clear)),by change held x s r o+3 ≤ b; omega⟩
  unfold time
  unfold B at cost
  omega

end Attempt
end URMBitRun.Graph

#print axioms URMBitRun.Graph.Attempt.step
#print axioms URMBitRun.Graph.Attempt.Fits
#print axioms URMBitRun.Graph.Attempt.pass
