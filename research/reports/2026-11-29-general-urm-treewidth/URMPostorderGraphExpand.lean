import URMPostorderGraphChildren

/-!
One expansion at any guess. The separator and child writer share the
width clock. The input graph, guess and current dictionary return on
all three exits. No candidate lists are supplied by the caller.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Expand
open URMSeparator
open Preparation (File file)
open Reply (ids)
variable {p w k : Nat} {U : List (BitVec p)}

inductive Reply where
  | leaf
  | failed
  | fork (b : Scatter.Bank)
  deriving DecidableEq

def Reply.cells : Reply → Nat
  | .fork b => b.cells+2
  | .leaf => 2
  | .failed => 2

inductive State where
  | call (s : Separate.State)
  | write (x : File) (s : Fan.State)
  | done (k : Nat) (x : File) (o : Reply)

def start (k : Nat) (x : File) := State.call (Separate.start k x)

def dispatch (k : Nat) (x : File) : Separate.Output → State
  | .leaf => .done k x .leaf
  | .failed => .done k x .failed
  | .found z g n i t => .write {x with clock := 0} (Fan.start x.clock k z g n i t)

def step : State → Option State
  | .call s => match Separate.step s with
    | some y => some (.call y)
    | none => match s with
      | .done k x o => some (dispatch k x o)
      | _ => none
  | .write x s => match Fan.step s with
    | some y => some (.write x y)
    | none => match s with
      | .last k a => some (.done k {x with clock := a.clock} (.fork a.out))
      | _ => none
  | .done .. => none

def Fits (b : Nat) : State → Prop
  | .call s => ∃ n, n+2 ≤ b ∧ Separate.Fits n s
  | .write x s => x.cells+Fan.credit s+2 ≤ b
  | .done k x o => k+x.cells+o.cells+2 ≤ b

def localTime (p m d k c : Nat) :=
  if d ≤ 3*k+1 then Allowances.time k d+8*k+3 else Separate.time p m d k c

def time (p m d k c : Nat) := localTime p m d k c+Children.time p k d+2
def space (p m d k : Nat) := Separate.space p m d k+Fan.space p k d+2

def answer (es : List (Row p w)) (U : List (BitVec p)) (k : Nat) :=
  TerminalSearch.run (Build.graph names es) (ids U) ((ids U).take (3*k+1)) k

def trials (es : List (Row p w)) (U : List (BitVec p)) (k : Nat) :=
  if U.length ≤ 3*k+1 then 0 else (answer es U k).1

def Correct (es : List (Row p w)) (U : List (BitVec p)) (k : Nat) (o : Reply) :=
  if U.length ≤ 3*k+1 then o = .leaf else
    match (answer es U k).2 with
    | none => o = .failed
    | some (D,f) => ∃ j : Children.Jobs p,
        j.read = First.fork (ids U) (3*k+1) D f ∧ o = .fork j.bank

theorem halt (k : Nat) (x : File) (o : Reply) : step (.done k x o) = none := rfl

private theorem write {z n : Nat} {g i bits : Links.Tape} {D : List Nat} {f : Nat → Bool}
    (x : File) (nd : (ids U).Nodup) (large : 3*k+1 ≤ U.length)
    (ok : Separate.Correct U (3*k+1) (.found z g n i bits) (some (D,f)))
    {b : Nat} (width : x.clock = p) (room : x.cells+Fan.space p k U.length+2 ≤ b) :
    ∃ m, ∃ j : Children.Jobs p, j.read = First.fork (ids U) (3*k+1) D f ∧
      m ≤ Children.time p k U.length+1 ∧
      Segment step (Fits b) (dispatch k x (.found z g n i bits)) m (.done k x (.fork j.bank)) ∧
      Fits b (.done k x (.fork j.bank)) := by
  obtain ⟨j,eq,l,r⟩ := Children.pass nd large ok
  have f := r.bound r.run (Nat.le_refl _)
  have u := Segment.stage (g := step) (Q := Fits b) r (State.write {x with clock := 0})
    (by intro y v; simp only [Fits,File.cells] at room ⊢; omega)
    (by intro a c e; simp only [step,e])
    (z := .done k x (.fork j.bank)) (by rw [step,Fan.halt]; simp [Fan.finish,Scatter.start,← width])
  rw [dispatch,width]
  refine ⟨_,j,eq,by omega,u,?_⟩
  simp only [Fits,Reply.cells,Fan.finish,Fan.credit,Scatter.start,Scatter.credit,
    List.length_nil] at f ⊢
  omega

private theorem finish (es : List (Row p w)) (nd : (ids U).Nodup) (k : Nat)
    (o : Separate.Output)
    (last : Separate.Fits (Separate.space p es.length U.length k) (.done k (file es U) o))
    (ok : if U.length ≤ 3*k+1 then o = .leaf
      else Separate.Correct U (3*k+1) o (answer es U k).2) :
    let x := file es U
    let b := space p es.length U.length k
    ∃ m y, m ≤ Children.time p k U.length+1 ∧
      Segment step (Fits b) (dispatch k x o) m (.done k x y) ∧
      Fits b (.done k x y) ∧ Correct es U k y := by
  rw [Separate.Fits] at last
  dsimp only
  unfold Correct
  split at ok
  · rename_i small
    subst o
    exact ⟨0,.leaf,Nat.zero_le _,.nil _,by rw [Fits,space,Reply.cells]; omega,by simp [small]⟩
  · rename_i large
    simp only [ite_eq_right large]
    cases h : (answer es U k).2 with
    | none =>
      rw [h] at ok
      change o = .failed at ok
      subst o
      exact ⟨0,.failed,Nat.zero_le _,.nil _,by rw [Fits,space,Reply.cells]; omega,rfl⟩
    | some pair =>
      obtain ⟨D,f⟩ := pair
      rw [h] at ok
      cases o with
      | leaf | failed =>
        obtain ⟨_,_,_,_,_,_,_,e,_⟩ := ok
        contradiction
      | found z g n i t =>
        obtain ⟨m,j,eq,l,r,a⟩ := write (file es U) nd (by omega) ok
          (b := space p es.length U.length k) rfl (by unfold space; omega)
        exact ⟨m,.fork j.bank,l,r,a,j,eq,rfl⟩

theorem pass (es : List (Row p w)) (nd : (ids U).Nodup) (k : Nat) :
    let x := file es U
    let b := space p es.length U.length k
    ∃ n o, n ≤ time p es.length U.length k (trials es U k) ∧
      Segment step (Fits b) (start k x) n (.done k x o) ∧
      Fits b (.done k x o) ∧ Correct es U k o := by
  let x := file es U
  let b := space p es.length U.length k
  let K := Separate.space p es.length U.length k
  have localRun : ∃ n o, n ≤ localTime p es.length U.length k (trials es U k) ∧
      Segment Separate.step (Separate.Fits K) (Separate.start k x) n (.done k x o) ∧
      Separate.Fits K (.done k x o) ∧
      (if U.length ≤ 3*k+1 then o = .leaf else Separate.Correct U (3*k+1) o (answer es U k).2) := by
    by_cases h : U.length ≤ 3*k+1
    · obtain ⟨m,l,r,a⟩ := Separate.leaf es k h
      refine ⟨m,.leaf,?_,r,a,by simp [h]⟩
      simpa only [localTime,ite_eq_left h] using l
    · have eq : ids (U.take (3*k+1)) = (ids U).take (3*k+1) := List.map_take
      have z := Separate.split es k nd (Nat.lt_of_not_ge h)
      dsimp only at z
      rw [eq] at z
      rw [localTime,ite_eq_right h,trials,ite_eq_right h]
      simp only [ite_eq_right h]
      exact z
  obtain ⟨n,o,l,r,a,h⟩ := localRun
  have fit : ∀ s, Separate.Fits K s → Fits b (.call s) :=
    fun _ e => ⟨K,by unfold K b space; omega,e⟩
  have v := r.embed (g := step) (Q := Fits b) State.call fit (by intro s t e; simp only [step,e])
  obtain ⟨m,y,c,t,g,ok⟩ := finish es nd k o a h
  exact ⟨_,y,by unfold time; omega,v.append (.next (fit _ a) rfl t),g,ok⟩

end URMBitRun.Graph.Expand

#print axioms URMBitRun.Graph.Expand.step
#print axioms URMBitRun.Graph.Expand.Fits
#print axioms URMBitRun.Graph.Expand.Correct
#print axioms URMBitRun.Graph.Expand.halt
#print axioms URMBitRun.Graph.Expand.pass
