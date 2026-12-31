import URMPostorderGraphSetup

/-!
Clear all five columns after the planner has restored them. Retain
the arbitrary suffix, reversed. Spend the old stride exactly down to
three marks, using the vacant m stack for the second copy of p.
-/
namespace URMBitRun.Graph.Release
open Packet

structure State where
  input : Bits
  saved : Bits
  p : Nat
  r : Nat
  w : Nat
  m : Nat
  clock : Nat
  data : Columns
  deriving DecidableEq, Repr

def step (s : State) : Option State :=
  match s.input with
  | x::xs => some {s with input := xs, saved := x::s.saved}
  | [] => match s.p,s.r,s.w,s.m with
    | p+1,_,_,_ => some {s with p := p, r := s.r+1, clock := s.clock-1}
    | 0,r+1,_,_ => some {s with r := r, clock := s.clock-1}
    | 0,0,w+1,_ => some {s with w := w, clock := s.clock-1}
    | 0,0,0,m+1 => some {s with m := m}
    | 0,0,0,0 => match s.data with
      | ⟨_::xs,_,_,_,_⟩ => some {s with data := {s.data with x := xs}}
      | ⟨[],_::ys,_,_,_⟩ => some {s with data := {s.data with y := ys}}
      | ⟨[],[],_::rs,_,_⟩ => some {s with data := {s.data with required := rs}}
      | ⟨[],[],[],_::a,_⟩ => some {s with data := {s.data with allowed := a}}
      | ⟨[],[],[],[],_::v⟩ => some {s with data := {s.data with score := v}}
      | ⟨[],[],[],[],[]⟩ => none

def cells (s : State) :=
  s.input.length+s.saved.length+s.p+s.r+s.w+s.m+s.clock+s.data.bits

def valid (s : State) := s.clock = 2*s.p+s.r+s.w+3
def time (s : State) := s.input.length+2*s.p+s.r+s.w+s.m+s.data.bits
def suffix (s : State) := s.input.reverse ++ s.saved
def finish (xs : Bits) : State := ⟨[],xs,0,0,0,0,3,{}⟩

theorem drain (s : State) (ok : valid s) {K : Nat} (le : cells s ≤ K) :
    Span step cells K s (time s) (finish (suffix s)) := by
  cases e : step s with
  | none =>
    obtain ⟨xs,ys,p,r,w,m,c,d⟩ := s
    simp only [step] at e
    split at e <;> repeat' split at e
    all_goals try contradiction
    subst_vars
    simp only [valid] at ok
    subst c
    exact .stop le
  | some t =>
    have inv : valid t ∧ cells t ≤ cells s ∧ time s = time t + 1 ∧ suffix t = suffix s := by
      obtain ⟨xs,ys,p,r,w,m,c,d⟩ := s
      simp only [step] at e
      split at e <;> repeat' split at e
      all_goals try contradiction
      all_goals
        cases e
        subst_vars
        simp only [valid,cells,time,suffix,Columns.bits,List.length_cons,List.length_nil,
          List.reverse_cons,List.append_assoc,List.singleton_append] at *
        exact ⟨by omega,by omega,by omega,trivial⟩
    rw [inv.2.2.1,← inv.2.2.2]
    exact .next le e (drain t inv.1 (Nat.le_trans inv.2.1 le))
termination_by time s
decreasing_by omega

variable {p w : Nat}
def start (es : List (Row p w)) (tail : Bits) : State :=
  ⟨tail,[],p,0,w,es.length,stride p w,columns es⟩

theorem budget (es : List (Row p w)) (tail : Bits) :
    let N := (packet es).length
    let s := start es tail
    time s ≤ 2*N + tail.length ∧
    Span step cells (3*N+tail.length) s (time s) (finish tail.reverse) := by
  intro N s
  have size : time s ≤ 2*N+tail.length ∧ cells s ≤ 3*N+tail.length := by
    simp only [s,start,cells,time,column_length,stride,N,packet,file,unary,List.length_append,
      List.length_replicate,List.length_cons,List.length_nil]
    omega
  refine ⟨size.1,?_⟩
  have z := drain s (by simp only [valid,s,start,stride]; omega) size.2
  simpa only [suffix,s,start,List.append_nil] using z

end URMBitRun.Graph.Release

#print axioms URMBitRun.Graph.Release.step
#print axioms URMBitRun.Graph.Release.drain
#print axioms URMBitRun.Graph.Release.budget
