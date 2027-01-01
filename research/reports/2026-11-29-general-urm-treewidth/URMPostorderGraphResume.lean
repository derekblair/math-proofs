import URMPostorderGraphAllocate

/-!
Resume the grouping machine at the dictionary produced by Index.front.
Cancel the already completed prefix using determinism. The least
admissible reserve converts the planner's relational storage bound
into a number for Span. No transition computes this quantity.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Resume
open Trial (Word)
open URMSeparator
variable {p w : Nat}

private theorem minimum (P : Nat → Prop) (n : Nat) (ok : P n) :
    ∃ m, P m ∧ ∀ i, P i → m ≤ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ i, i < n ∧ P i
    · obtain ⟨i,h,r⟩ := smaller
      exact ih i h r
    exact ⟨n,ok,fun i r => Nat.le_of_not_gt (fun h => smaller ⟨i,h,r⟩)⟩

private theorem priced (s : Allocate.State) :
    ∃ m, ∀ i, Allocate.Fits i s → Allocate.Fits m s ∧ m ≤ i := by
  by_cases h : ∃ i, Allocate.Fits i s
  · obtain ⟨i,r⟩ := h
    obtain ⟨m,k,l⟩ := minimum (fun b => Allocate.Fits b s) i r
    exact ⟨m,fun j p => ⟨k,l j p⟩⟩
  exact ⟨0,fun i p => False.elim (h ⟨i,p⟩)⟩

noncomputable def reserve (s : Allocate.State) := Classical.choose (priced s)

theorem reserve_spec {s : Allocate.State} {i : Nat} (h : Allocate.Fits i s) :
    Allocate.Fits (reserve s) s ∧ reserve s ≤ i :=
  Classical.choose_spec (priced s) i h

def front (s : First.Front) := Allocate.State.find (.front (.front s))

private theorem fixed (s : First.Front) (h : First.ready s = true) : First.advance s = some s := by
  cases s with
  | setup s =>
    obtain ⟨a,b,c⟩ := of_decide_eq_true h
    simp only [First.advance,Setup.run,Process.step,Setup.prep,ite_eq_left a,Clocks.step,b,
      Index.route,ite_eq_left c]
  | _ => contradiction

/-- At a ready state the standalone index machine loops. Omit those
steps before routing into the search. -/
private theorem enter {s t : First.Front} {n : Nat} (r : Run First.advance s n t) :
    ∃ i, Run Allocate.step (front s) i (front t) := by
  induction r with
  | nil => exact ⟨0,.nil _⟩
  | @next x y z n e _ ih =>
    obtain ⟨i,q⟩ := ih
    cases a : First.ready x with
    | false =>
      refine ⟨i+1,.next ?_ q⟩
      simp only [front,Allocate.step,Planner.step,Planner.ready,First.step,a,
        Bool.false_eq_true,ite_false,e,Option.map_some]
    | true =>
      have xy : x = y := Option.some.inj ((fixed x a).symm.trans e)
      subst y
      exact ⟨i,q⟩

theorem span {s t : Allocate.State} {n b : Nat}
    (r : Run Allocate.step s n t)
    (fit : ∀ i z, Run Allocate.step s i z → Allocate.Fits b z) :
    Span Allocate.step reserve b s n t := by
  induction r with
  | nil => exact .stop (reserve_spec (fit _ _ (.nil _))).2
  | next e _ ih =>
    exact .next (reserve_spec (fit _ _ (.nil _))).2 e
      (ih (fun _ _ q => fit _ _ (.next e q)))

def time (es : List (Row p w)) :=
  let u := Build.labels names es
  Allocate.time (packet es).length p es.length u.length (Build.search (Build.graph names es) u).2.1

def space (es : List (Row p w)) (tail : Word) :=
  let u := Build.labels names es
  Allocate.space (packet es).length tail.length p es.length u.length
    (Build.search (Build.graph names es) u).2.1

theorem pass (es : List (Row p w)) (tail : Word) :
    ∃ n, n ≤ time es ∧ Span Allocate.step reserve (space es tail)
      (front (.setup (Index.indexed es tail ()))) n (.group (Groups.finish es tail)) := by
  obtain ⟨_,_,r⟩ := Index.front some (fun _ : Unit => 0) () es tail (fun x => (true,x))
  obtain ⟨i,head⟩ := enter r.run
  obtain ⟨m,le,all,stop,_,_,cap⟩ := Allocate.pass es tail
  obtain ⟨_,rest⟩ := all.split stop head
  exact ⟨m-i,Nat.le_trans (Nat.sub_le _ _) le,
    span rest (fun _ _ h => (cap _ _ (head.append h)).2)⟩

end URMBitRun.Graph.Resume

#print axioms URMBitRun.Graph.Resume.reserve_spec
#print axioms URMBitRun.Graph.Resume.pass
