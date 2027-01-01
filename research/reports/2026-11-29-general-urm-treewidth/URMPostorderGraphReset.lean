import URMPostorderGraphSchedule

/-!
Reclaim the terminal controller at a leaf, on exhaustion or after the
recovery scan. Only the guess, graph, dictionary and answer will remain.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Reset
open Links (Tape)

structure State where
  todo : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  choices : Terminals.Stack
  side : Tape

def start (v : Client.TrialState) (side : Tape) : State :=
  let a := v.2 none
  let b := v.2 (some true)
  let c := v.2 (some false)
  ⟨v.1.todo,a.1,a.2,b.1,b.2,c.1,c.2,v.1.stack,side⟩

def empty : State := ⟨0,0,0,0,0,0,0,[],[]⟩

def step : State → Option State
  | ⟨n+1,a,b,c,d,e,f,g,h⟩ => some ⟨n,a,b,c,d,e,f,g,h⟩
  | ⟨0,a+1,b,c,d,e,f,g,h⟩ => some ⟨0,a,b,c,d,e,f,g,h⟩
  | ⟨0,0,b+1,c,d,e,f,g,h⟩ => some ⟨0,0,b,c,d,e,f,g,h⟩
  | ⟨0,0,0,c+1,d,e,f,g,h⟩ => some ⟨0,0,0,c,d,e,f,g,h⟩
  | ⟨0,0,0,0,d+1,e,f,g,h⟩ => some ⟨0,0,0,0,d,e,f,g,h⟩
  | ⟨0,0,0,0,0,e+1,f,g,h⟩ => some ⟨0,0,0,0,0,e,f,g,h⟩
  | ⟨0,0,0,0,0,0,f+1,g,h⟩ => some ⟨0,0,0,0,0,0,f,g,h⟩
  | ⟨0,0,0,0,0,0,0,_::g,h⟩ => some ⟨0,0,0,0,0,0,0,g,h⟩
  | ⟨0,0,0,0,0,0,0,[],_::h⟩ => some ⟨0,0,0,0,0,0,0,[],h⟩
  | ⟨0,0,0,0,0,0,0,[],[]⟩ => none

def time (j : State) := j.todo+j.a+j.b+j.c+j.d+j.e+j.f+j.choices.length+j.side.length
def cells (j : State) := time j+j.choices.length+j.side.length

private theorem spec (j : State) :
    match step j with
    | some u => time j = time u+1 ∧ cells u ≤ cells j
    | none => j = empty ∧ time j = 0 := by
  fun_cases step j <;> simp [cells,time,empty] <;> omega

theorem pass (j : State) : Span step cells (cells j) j (time j) empty := by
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

theorem size (v : Client.TrialState) (i : Tape) :
    cells (start v i)+2 = Limits.storage v + 2*i.length := by
  simp only [start,cells,time,Limits.storage,Terminals.cells,Limits.amount]
  omega

end URMBitRun.Graph.Reset

#print axioms URMBitRun.Graph.Reset.pass
#print axioms URMBitRun.Graph.Reset.size
