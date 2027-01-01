import URMPostorderGraphWeave
import URMPostorderGraphBridges

/-!
A single capacity writer. The original unused allowance runs the first
two passes. Park it during the unit pass. Move it out and back once to
create a private search budget, preserving the controller's counter.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Capacity
open Links (Tape flat)
open Copies (Edge width parallel)

inductive State where
  | links (t f : Tape) (s : Copies.State)
  | terminals (f : Tape) (s : Copies.State)
  | free (r : Nat) (s : Copies.State)
  | borrow (c : Nat) (o : Tape) (due via : Nat)
  | restore (c : Nat) (o : Tape) (via bank budget : Nat)
  | done (c : Nat) (o : Tape) (bank budget : Nat)

def start (c r : Nat) (l t f : Tape) :=
  State.links t f ⟨.check,c,0,r,0,l,[],[]⟩

def ready : Copies.State → Bool
  | ⟨.done,_,0,_,0,[],[],_⟩ => true
  | _ => false

private theorem clean (s : Copies.State) (h : ready s = true) :
    s.spent = 0 ∧ s.used = 0 ∧ s.input = [] ∧ s.via = [] ∧ Copies.step s = none := by
  unfold ready at h
  split at h
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  contradiction

def step : State → Option State
  | .links t f s => if ready s then some (.terminals f ⟨.check,s.clock,0,s.due,0,t,[],s.out⟩)
    else (Copies.step s).map (.links t f)
  | .terminals f s => if ready s then some (.free s.due ⟨.check,s.clock,0,0,0,f,[],s.out⟩)
    else (Copies.step s).map (.terminals f)
  | .free r s => if ready s then some (.borrow s.clock s.out r s.due)
    else (Copies.step s).map (.free r)
  | .borrow c o (d+1) v => some (.borrow c o d (v+1))
  | .borrow c o 0 v => some (.restore c o v 0 0)
  | .restore c o (v+1) b r => some (.restore c o v (b+1) (r+1))
  | .restore c o 0 b r => some (.done c o b r)
  | .done .. => none

def cells : State → Nat
  | .links t f s => Copies.cells s+2*(t.length+f.length)+3
  | .terminals f s => Copies.cells s+2*f.length+3
  | .free r s => Copies.cells s+r+3
  | .borrow c o d v => c+2*o.length+d+v+6
  | .restore c o v b r => c+2*o.length+v+b+r+6
  | .done c o b r => c+2*o.length+b+r+6

def time (p r l t f : Nat) :=
  Copies.time p r l + Copies.time p r t + Copies.time p 0 f + 2*r+5

def space (p r n : Nat) := width p+2*(width p*n)+2*r+6

private theorem borrow (c d v : Nat) (o : Tape) :
    Run step (.borrow c o d v) (d+1) (.restore c o (v+d) 0 0) := by
  induction d generalizing v with
  | zero => exact .one rfl
  | succ d ih =>
    rw [show v+(d+1) = v+1+d by omega]
    exact .next rfl (ih _)

private theorem restore (c v b r : Nat) (o : Tape) :
    Run step (.restore c o v b r) (v+1) (.done c o (b+v) (r+v)) := by
  induction v generalizing b r with
  | zero => exact .one rfl
  | succ v ih =>
    rw [show b+(v+1) = b+1+v by omega, show r+(v+1) = r+1+v by omega]
    exact .next rfl (ih _ _)

private theorem monotone (x y : State) (e : step x = some y) : cells x ≤ cells y := by
  cases x with
  | links t f s | terminals f s | free r s =>
    rw [step] at e
    split at e
    · rename_i h
      obtain ⟨a,b,c,d,_⟩ := clean s h
      cases e
      simp only [cells,Copies.cells,a,b,c,d,List.length_nil]
      omega
    · obtain ⟨z,h,rfl⟩ := Option.map_eq_some_iff.mp e
      have := Copies.monotone _ _ h
      simp only [cells]; omega
  | borrow c o d v => cases d <;> cases e <;> simp only [cells] <;> omega
  | restore c o v b r => cases v <;> cases e <;> simp only [cells] <;> omega
  | done => contradiction

private theorem lift {s t : Copies.State} {n : Nat} (a : Run Copies.step s n t) (i : Copies.State → State)
    (move : ∀ x y, Copies.step x = some y → step (i x) = some (i y)) :
    Run step (i s) n (i t) := by
  induction a with
  | nil => exact .nil _
  | next e _ ih => exact .next (move _ _ e) ih

def output (r : Nat) (l t f : List Edge) := f ++ (parallel r t ++ parallel r l)

theorem call (p r : Nat) (l t f : List Edge) :
    Run step (start (width p) r (flat p l.reverse) (flat p t.reverse) (flat p f.reverse))
      (time p r l.length t.length f.length)
      (.done (width p) (flat p (output r l t f)) r r) := by
  let a := flat p (parallel r l)
  let b := flat p (parallel r t) ++ a
  let o := flat p f ++ b
  have h := Copies.call p r l []
  rw [List.append_nil] at h
  have j := Copies.call p 0 f b
  rw [Copies.parallel_zero] at j
  have h₁ := lift h (State.links (flat p t.reverse) (flat p f.reverse))
    (by intro x y e; rw [step]; split
        · rename_i h; rw [(clean x h).2.2.2.2] at e; contradiction
        · rw [e]; rfl)
  have h₂ := lift (Copies.call p r t a) (State.terminals (flat p f.reverse))
    (by intro x y e; rw [step]; split
        · rename_i h; rw [(clean x h).2.2.2.2] at e; contradiction
        · rw [e]; rfl)
  have h₃ := lift j (State.free r)
    (by intro x y e; rw [step]; split
        · rename_i h; rw [(clean x h).2.2.2.2] at e; contradiction
        · rw [e]; rfl)
  have k := borrow (width p) r 0 o
  have u := restore (width p) r 0 0 o
  simp only [Nat.zero_add] at k u
  rw [output,Links.flat_append,Links.flat_append,
    show time p r l.length t.length f.length =
      Copies.time p r l.length+(Copies.time p r t.length+(Copies.time p 0 f.length+
        ((r+1+(r+1))+1)+1)+1) by unfold time; omega]
  exact h₁.append (.next rfl (h₂.append (.next rfl (h₃.append (.next rfl (k.append u))))))

theorem pass (p r : Nat) (l t f : List Edge) :
    Span step cells (space p r (output r l t f).length)
      (start (width p) r (flat p l.reverse) (flat p t.reverse) (flat p f.reverse))
      (time p r l.length t.length f.length)
      (.done (width p) (flat p (output r l t f)) r r) := by
  suffices ∀ s n t, Run step s n t → Span step cells (cells t) s n t by
    have h := this _ _ _ (call p r l t f)
    simp only [cells,Links.flat_length] at h
    rw [space,show 2*r = r+r by omega,← Nat.add_assoc _ r r]
    exact h
  intro s n t h
  induction h with
  | nil => exact .stop (Nat.le_refl _)
  | next e _ ih =>
    exact .next (Nat.le_trans (monotone _ _ e) (ih.bound (.nil _) (Nat.zero_le _))) e ih

end URMBitRun.Graph.Capacity

#print axioms URMBitRun.Graph.Capacity.step
#print axioms URMBitRun.Graph.Capacity.call
#print axioms URMBitRun.Graph.Capacity.pass
