import URMPostorderGraphGrow

/-!
One independent width attempt. Make the backup on the return leg of
a framed transfer. If any call failed, erase the entire output, raise
the unary guess and begin again with the saved root dictionary.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Guess
open URMSeparator
open Agenda (Context)
open Reply (ids)
open Frame (Item Stack item)
variable {p w : Nat}

inductive State where
  | push (c : Context) (s : Frame.State)
  | copy (c : Context) (s : Frame.State) (x : Item)
  | run (x : Item) (s : Agenda.State)
  | clear (c : Context) (x : Item) (out : Stack)
  | done (c : Context) (x : Item) (out : Stack)

def start (c : Context) (x : Item) := State.push c (x,[.stop false])

def raiseGuess (c : Context) := {c with guess := c.guess+1}

def step : State → Option State
  | .push c s => match Frame.push s with
    | some t => some (.push c t)
    | none => some (.copy c (Frame.empty,s.2) Frame.empty)
  | .copy c s x => match Frame.pop s,Frame.pop (x,s.2) with
    | some t,some y => some (.copy c t y.1)
    | none,none => match s.2 with
      | .stop false::_ => some (.run x (Agenda.start c Descent.fresh s.1))
      | _ => none
    | _,_ => none
  | .run x s => match Agenda.step s with
    | some t => some (.run x t)
    | none => match s with
      | .back c m => if m.bad then some (.clear c x m.out) else some (.done c x m.out)
      | _ => none
  | .clear c x (_::t) => some (.clear c x t)
  | .clear c x [] => some (start (raiseGuess c) x)
  | .done .. => none

/-- Units of three bits, including the five-way control. -/
def Fits (b : Nat) : State → Prop
  | .push c s => c.size+Frame.size s+1 ≤ b
  | .copy c s x => c.size+Frame.size s+x.size+1 ≤ b
  | .run x s => ∃ n, x.size+n+1 ≤ b ∧ Agenda.Fits n s
  | .clear c x t | .done c x t => c.size+x.size+t.length+1 ≤ b

def space (p m d k : Nat) := Descent.space p m d k+2*(d+d*p)+3
def time (p m d k : Nat) := Descent.time p m d k+2*(d+d*p)+Descent.space p m d k+4

private theorem duplicate (c : Context) (x : Item) (b : Nat)
    (l : c.size+2*x.size+3 ≤ b) :
    Segment step (Fits b) (start c x) (2*x.size+2)
      (.run x (Agenda.start c Descent.fresh x)) := by
  obtain ⟨p,q⟩ := Frame.pass false x []
  let f := fun s : Frame.State => State.copy c s s.1
  have a := Segment.stage (g := step) (Q := Fits b) p (State.push c)
    (by intro s e; simp only [Fits,List.length_nil] at *; omega)
    (by intro s t e; simp only [step,e])
    (z := f (Frame.empty,Frame.save false x [])) rfl
  have u := Segment.stage (g := step) (Q := Fits b) q f
    (by intro s e; simp only [f,Fits,Frame.size,List.length_nil] at e ⊢; omega)
    (by intro s t e; simp only [step,f,show (s.1,s.2) = s from rfl,e])
    (z := .run x (Agenda.start c Descent.fresh x)) rfl
  rw [show 2*x.size+2 = x.size+1+(x.size+1) by omega]
  exact a.append u

private theorem discard (c : Context) (x : Item) (t : Stack) (b : Nat)
    (l : c.size+x.size+t.length+1 ≤ b) :
    Segment step (Fits b) (.clear c x t) (t.length+1) (start (raiseGuess c) x) := by
  induction t with
  | nil => exact .next l rfl (.nil _)
  | cons a t ih =>
    rw [List.length_cons] at l ⊢
    exact .next l rfl (ih (by omega))

def Exit (p : Nat) (c : Context) (x : Item) (b : Nat) (s : State) : Option Bags → Prop
  | none => s = start (raiseGuess c) x
  | some t => ∃ o, s = .done c x o ∧ Traversal.Written p t [] o ∧ Fits b s

theorem attempt (es : List (Row p w)) (U : List (BitVec p)) (nd : (ids U).Nodup) (k : Nat) :
    let c := Descent.context es k
    let x := item U
    let b := space p es.length U.length k
    ∃ n s, n ≤ time p es.length U.length k ∧ Segment step (Fits b) (start c x) n s ∧
      Exit p c x b s (Build.grow (Build.graph names es) k U.length [] (ids U)).2 := by
  let c := Descent.context es k
  let x := item U
  let A := Descent.space p es.length U.length k
  let b := space p es.length U.length k
  have xs : x.size = U.length+U.length*p := by simp only [x,Frame.Item.size,item,Dict.length_file]
  have room : c.size+2*x.size+3 ≤ b := by
    simp only [b,space,Descent.space,c,Descent.context,Context.size,Weave.endpoints,
      Query.tape_length,xs]; omega
  have pre := duplicate c x b room
  obtain ⟨n,y,l,r,stop,_,bad,printed,pref⟩ := Descent.pass es U nd k
  have bound : ∀ {i z}, Run Agenda.step (Agenda.start c Descent.fresh x) i z →
      Agenda.Fits A z := fun h => (pref _ _ h).2
  have seg := Segment.ofRun r bound
  have transfer : ∀ z, Agenda.Fits A z → Fits b (.run x z) :=
    fun _ h => ⟨A,by unfold b space A; omega,h⟩
  have call := seg.embed (g := step) (Q := Fits b) (State.run x) transfer
    (by intro s t e; simp only [step,e])
  have endFit := transfer _ (bound r)
  have sz : c.size+y.size+2 ≤ A := bound r
  have cap : c.size+x.size+y.out.length+1 ≤ b := by
    unfold Agenda.Memory.size at sz
    unfold A at sz
    unfold b space; omega
  cases e : (Build.grow (Build.graph names es) k U.length [] (ids U)).2 with
  | none =>
    rw [e] at bad
    have go : step (.run x (.back c y)) = some (.clear c x y.out) := by
      simp only [step,show Agenda.step (.back c y) = none from stop,bad,Option.isNone_none,ite_true]
    have s := (pre.append call).append (.next endFit go (discard c x y.out b cap))
    refine ⟨_,_,?_,s,rfl⟩
    unfold time; unfold A Agenda.Memory.size at sz; omega
  | some t =>
    rw [e] at bad
    have go : step (.run x (.back c y)) = some (.done c x y.out) := by
      simp only [step,show Agenda.step (.back c y) = none from stop,bad,Option.isNone_some,
        Bool.false_eq_true,ite_false]
    have s := (pre.append call).append (.next endFit go (.nil _))
    exact ⟨_,_,by unfold time; omega,s,y.out,rfl,printed t e,cap⟩

end URMBitRun.Graph.Guess

#print axioms URMBitRun.Graph.Guess.step
#print axioms URMBitRun.Graph.Guess.Fits
#print axioms URMBitRun.Graph.Guess.attempt
