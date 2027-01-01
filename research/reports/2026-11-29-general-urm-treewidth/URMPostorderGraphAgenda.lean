import URMPostorderGraphExpand
import URMPostorderGraphFrame

/-!
Depth-first controller for one width guess. The waiting stack contains
only right dictionaries. Each output frame is a bag, with its arity in
the sentinel. On failure latch a bit and continue the waiting siblings,
as in Build.merge. No recursion depth or loop bound in the controller.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Agenda
open Frame (Item Stack)
open Links (Tape)

structure Context where
  guess : Nat
  width : Nat
  rows : Nat
  edges : Tape
  deriving DecidableEq

def Context.size (c : Context) := c.guess+c.width+c.rows+2*c.edges.length
def input (c : Context) (x : Item) : Preparation.File :=
  ⟨c.width,c.rows,c.edges,x.n,x.data⟩

structure Memory where
  wait : Stack
  out : Stack
  bad : Bool
  deriving DecidableEq

def Memory.size (m : Memory) := m.wait.length+m.out.length+1

def visit (m : Memory) (b : Bool) (x : Item) : Memory :=
  {m with out := Frame.save b x m.out}

def park (m : Memory) (x : Item) : Memory :=
  {m with wait := Frame.save false x m.wait}

def reject (m : Memory) : Memory := {m with bad := true}

/-- Discard the old dictionary and the now redundant six length stacks. -/
structure Waste where
  count : Nat
  data : Tape
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

def zero : Waste := ⟨0,[],0,0,0,0,0,0⟩

def waste (x : Item) (u : Scatter.Bank) : Waste :=
  ⟨x.n,x.data,u.bag.border,u.bag.inside,u.left.border,u.left.inside,u.right.border,u.right.inside⟩

def Waste.size (w : Waste) := w.count+w.data.length+w.a+w.b+w.c+w.d+w.e+w.f

def erase : Waste → Option Waste
  | ⟨n+1,t,a,b,c,d,e,f⟩ => some ⟨n,t,a,b,c,d,e,f⟩
  | ⟨0,_::t,a,b,c,d,e,f⟩ => some ⟨0,t,a,b,c,d,e,f⟩
  | ⟨0,[],a+1,b,c,d,e,f⟩ => some ⟨0,[],a,b,c,d,e,f⟩
  | ⟨0,[],0,b+1,c,d,e,f⟩ => some ⟨0,[],0,b,c,d,e,f⟩
  | ⟨0,[],0,0,c+1,d,e,f⟩ => some ⟨0,[],0,0,c,d,e,f⟩
  | ⟨0,[],0,0,0,d+1,e,f⟩ => some ⟨0,[],0,0,0,d,e,f⟩
  | ⟨0,[],0,0,0,0,e+1,f⟩ => some ⟨0,[],0,0,0,0,e,f⟩
  | ⟨0,[],0,0,0,0,0,f+1⟩ => some ⟨0,[],0,0,0,0,0,f⟩
  | ⟨0,[],0,0,0,0,0,0⟩ => none

private theorem drain (w : Waste) : Span erase Waste.size w.size w w.size zero := by
  have spec (u : Waste) : match erase u with
      | some v => u.size = v.size+1
      | none => u = zero ∧ u.size = 0 := by
    fun_cases erase u <;> simp [Waste.size,zero] <;> omega
  suffices ∀ n (u : Waste), u.size = n → u.size ≤ w.size → Span erase Waste.size w.size u n zero from
    this _ w rfl (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro u eq l
    have h := spec u
    cases e : erase u <;> rw [e] at h
    · rw [h.1] at l ⊢; exact .stop l
    · omega
  | succ n ih =>
    intro u eq l
    have h := spec u
    cases e : erase u <;> rw [e] at h
    · have := h.2; omega
    · exact .next l e (ih _ (by omega) (by omega))

structure Pending where
  bag : Item
  left : Item
  right : Item

def pending (u : Scatter.Bank) : Pending :=
  ⟨Frame.take u.bag,Frame.take u.left,Frame.take u.right⟩

def held : Option Pending → Nat
  | none => 0
  | some x => x.bag.size+x.left.size+x.right.size

def child : Option Item → Nat
  | none => 0
  | some x => x.size

inductive State where
  | call (m : Memory) (s : Expand.State)
  | clear (c : Context) (m : Memory) (u : Option Pending) (w : Waste)
  | queue (c : Context) (out : Stack) (bad : Bool) (bag left : Item) (s : Frame.State)
  | emit (c : Context) (wait : Stack) (bad : Bool) (next : Option Item) (s : Frame.State)
  | back (c : Context) (m : Memory)
  | restore (c : Context) (out : Stack) (bad : Bool) (s : Frame.State)

def start (c : Context) (m : Memory) (x : Item) := State.call m (Expand.start c.guess (input c x))

def leave (c : Context) (m : Memory) (x : Item) : Expand.Reply → State
  | .leaf => .emit c m.wait m.bad none (x,.stop false::m.out)
  | .failed => .clear c (reject m) none (waste x Scatter.blank)
  | .fork u => .clear c m (some (pending u)) (waste x u)

def step : State → Option State
  | .call m s => match Expand.step s with
    | some t => some (.call m t)
    | none => match s with
      | .done k x o => some (leave ⟨k,x.clock,x.rows,x.input⟩ m ⟨x.count,x.dict⟩ o)
      | _ => none
  | .clear c m u w => match erase w with
    | some t => some (.clear c m u t)
    | none => match u with
      | none => some (.back c m)
      | some r => some (.queue c m.out m.bad r.bag r.left (r.right,.stop false::m.wait))
  | .queue c o b a l s => match Frame.push s with
    | some t => some (.queue c o b a l t)
    | none => some (.emit c s.2 b (some l) (a,.stop true::o))
  | .emit c w b next s => match Frame.push s with
    | some t => some (.emit c w b next t)
    | none => match next with
      | none => some (.back c ⟨w,s.2,b⟩)
      | some x => some (start c ⟨w,s.2,b⟩ x)
  | .back c m => match m.wait with
    | [] => none
    | _::_ => some (.restore c m.out m.bad (Frame.empty,m.wait))
  | .restore c o b s => match Frame.pop s with
    | some t => some (.restore c o b t)
    | none => match s.2 with
      | .stop false::w => some (start c ⟨w,o,b⟩ s.1)
      | _ => none

/-- One unit reserves three bits, enough for all seven frame symbols.
The extra two units cover phase, failure and optional-payload tags. -/
def Fits (b : Nat) : State → Prop
  | .call m s => ∃ n, m.size+n+2 ≤ b ∧ Expand.Fits n s
  | .clear c m u w => c.size+m.size+held u+w.size+2 ≤ b
  | .queue c o _ a l s => c.size+o.length+a.size+l.size+Frame.size s+3 ≤ b
  | .emit c w _ n s => c.size+w.length+child n+Frame.size s+3 ≤ b
  | .back c m => c.size+m.size+2 ≤ b
  | .restore c o _ s => c.size+o.length+Frame.size s+3 ≤ b

def exit (c : Context) (m : Memory) (x : Item) : Expand.Reply → State
  | .leaf => .back c (visit m false x)
  | .failed => .back c (reject m)
  | .fork u =>
    let v := pending u
    start c (park (visit m true v.bag) v.right) v.left

variable (c : Context) (m : Memory) (x : Item)

private theorem send (next : Option Item) (h : Bool) :
    let n := c.size+m.size+x.size+child next+3
    Segment step (Fits n) (.emit c m.wait m.bad next (x,.stop h::m.out)) (x.size+1)
      (match next with
       | none => .back c (visit m h x)
       | some l => start c (visit m h x) l) := by
  apply Segment.stage (Frame.pass h x m.out).1 (State.emit c m.wait m.bad next)
  · intro s le; simp only [Fits,Memory.size]; omega
  · intro s t e; simp only [step,e]
  · cases next <;> rfl

theorem more {a b : Nat} (le : a ≤ b) (s : State) (h : Fits a s) : Fits b s := by
  cases s <;> simp only [Fits] at h ⊢
  · obtain ⟨n,l,r⟩ := h; exact ⟨n,Nat.le_trans l le,r⟩
  all_goals exact Nat.le_trans h le

theorem widen {a b n : Nat} {s t : State} (r : Segment step (Fits a) s n t) (l : a ≤ b) :
    Segment step (Fits b) s n t := r.embed id (more l) (fun _ _ h => h)

theorem resume (b : Nat) (ok : c.size+(park m x).size+2 ≤ b) :
    Segment step (Fits b) (.back c (park m x)) (x.size+2) (start c m x) := by
  have len := Frame.length false x m.wait
  have h : (park m x).wait ≠ [] := by
    intro e
    change Frame.save false x m.wait = [] at e
    rw [e,List.length_nil] at len; omega
  refine .next (by rw [Fits]; exact ok) ?_ (Segment.stage (Frame.pass false x m.wait).2
    (State.restore c m.out m.bad) ?_ ?_ rfl)
  · rw [step]
    cases e : (park m x).wait with
    | nil => contradiction
    | cons a t => dsimp only; rw [← e]; rfl
  · intro s l; simp only [park,Memory.size,Fits] at ok ⊢; omega
  · intro s t e; simp only [step,e]

set_option maxHeartbeats 800000 in
theorem route {B : Nat} (o : Expand.Reply)
    (room : Expand.Fits B (.done c.guess (input c x) o)) :
    let b := m.size+B+5
    ∃ n, n ≤ B+4 ∧ Segment step (Fits b) (.call m (.done c.guess (input c x) o)) n
      (exit c m x o) := by
  let b := m.size+B+5
  have fit : Fits b (.call m (.done c.guess (input c x) o)) :=
    ⟨B,by unfold b; omega,room⟩
  cases o with
  | leaf =>
    have le : c.size+x.size ≤ B := by
      simp only [Expand.Fits,Expand.Reply.cells,input,Preparation.File.cells,
        Context.size,Item.size] at room ⊢
      omega
    exact ⟨_,by omega,.next fit rfl (widen (send c m x none false) (by rw [child]; omega))⟩
  | failed =>
    let w := waste x Scatter.blank
    have l : c.size+w.size ≤ B := by
      simp only [Expand.Fits,Expand.Reply.cells,input,Preparation.File.cells,
        Context.size,w,waste,Waste.size,Scatter.blank,Scatter.empty] at room ⊢
      omega
    have r := Segment.stage (g := step) (Q := Fits b) (drain w)
      (State.clear c (reject m) none)
      (by intro y a; simp only [Fits,held,reject,Memory.size,b]; omega)
      (by intro s t e; simp only [step,e]) (z := .back c (reject m)) rfl
    exact ⟨_,by omega,.next fit rfl r⟩
  | fork u =>
    let w := waste x u
    let v := pending u
    have l : c.size+w.size+v.bag.size+v.left.size+v.right.size ≤ B := by
      simp only [Expand.Fits,Expand.Reply.cells,input,Preparation.File.cells,
        Context.size,w,waste,Waste.size,v,pending,Frame.take,Item.size,Scatter.Bank.cells,
        Scatter.File.cells] at room ⊢
      omega
    have r := Segment.stage (g := step) (Q := Fits b) (drain w)
      (State.clear c m (some v)) (by intro y a; rw [Fits,held]; unfold b; omega)
      (by intro s t e; simp only [step,e])
      (z := .queue c m.out m.bad v.bag v.left (v.right,.stop false::m.wait)) rfl
    have q := Segment.stage (g := step) (Q := Fits b) (Frame.pass false v.right m.wait).1
      (State.queue c m.out m.bad v.bag v.left)
      (by intro y a; simp only [Fits,b,Memory.size]; omega)
      (by intro s t e; simp only [step,e])
      (z := .emit c (park m v.right).wait m.bad (some v.left) (v.bag,.stop true::m.out)) rfl
    have a := widen (b := b) (send c (park m v.right) v.bag (some v.left) true)
      (by simp only [b,park,Memory.size,Frame.length,child]; omega)
    exact ⟨_,by omega,.next fit rfl ((r.append q).append a)⟩

end URMBitRun.Graph.Agenda

#print axioms URMBitRun.Graph.Agenda.step
#print axioms URMBitRun.Graph.Agenda.Fits
#print axioms URMBitRun.Graph.Agenda.resume
#print axioms URMBitRun.Graph.Agenda.route
