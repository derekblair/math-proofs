import URMPostorderTrialOrder

namespace URMBitRun

/-- A bound at both ends and at every intervening step. -/
inductive Span {α : Type} (f : α → Option α) (live : α → Nat) (cap : Nat) :
    α → Nat → α → Prop where
  | stop {s : α} : live s ≤ cap → Span f live cap s 0 s
  | next {s t u : α} {n : Nat} : live s ≤ cap → f s = some t →
      Span f live cap t n u → Span f live cap s (n+1) u

namespace Span
variable {α : Type} {f : α → Option α} {live : α → Nat} {cap n m : Nat} {s t u : α}

theorem run (h : Span f live cap s n t) : Run f s n t := by
  induction h with
  | stop => exact .nil _
  | next _ e _ ih => exact .next e ih

theorem append (a : Span f live cap s n t) (b : Span f live cap t m u) :
    Span f live cap s (n+m) u := by
  induction a with
  | stop => simpa using b
  | next ok e _ ih => rw [Nat.succ_add]; exact .next ok e (ih b)

theorem bound (h : Span f live cap s n t) (r : Run f s m u) (le : m ≤ n) : live u ≤ cap := by
  induction h generalizing m with
  | stop ok =>
    cases r with
    | nil => exact ok
    | next => omega
  | next ok e _ ih =>
    cases r with
    | nil => exact ok
    | next e' rest =>
      cases Option.some.inj (e.symm.trans e')
      exact ih rest (by omega)

end Span

namespace Trial
variable {α : Type}

/-- The handler has access to the physical word stack. It may change
that stack, and must restore the word before raising the return bit. -/
abbrev Handler (α : Type) := Word × α → Bool × Word × α

def drive (f : Handler α) (s : State × α) : Option (State × α) :=
  match s.1 with
  | ⟨.offer,d+1,w,0⟩ =>
    let (done,v,x) := f (w,s.2)
    some (⟨if done then .borrow else .offer,d+1,v,0⟩,x)
  | _ => (step s.1).map (fun t => (t,s.2))

def live (size : α → Nat) (s : State × α) := cells s.1 + size s.2

/-- Count extra steps before the final transition. Charge even a
temporarily longer shared word against the local space allowance. -/
inductive Call (f : Handler α) (size : α → Nat) (cap : Nat) :
    Word × α → Nat → Word × α → Prop where
  | ret {w : Word} {x : α} {y : Word × α} : w.length + size x ≤ cap →
      f (w,x) = (true,y) → Call f size cap (w,x) 0 y
  | more {w : Word} {x : α} {t y : Word × α} {n : Nat} : w.length + size x ≤ cap →
      f (w,x) = (false,t) → Call f size cap t n y → Call f size cap (w,x) (n+1) y

variable {f : Handler α} {size : α → Nat} {P a d k n : Nat} {s t : State}

/-- The controller can share the word in place for arbitrarily many steps. -/
theorem Call.embed {u v : Word × α} (h : Call f size (a+P) u n v)
    (le : k+1 ≤ d) (endSpace : v.1.length + size v.2 ≤ a+P) :
    Span (drive f) (live size) (d+a+2+P) (⟨.offer,k+1,u.1,0⟩,u.2)
      (n+1) (⟨.borrow,k+1,v.1,0⟩,v.2) := by
  induction h with
  | ret ok e =>
    refine .next (by simp only [live,cells]; omega) ?_ (.stop (by simp only [live,cells]; omega))
    simp [drive,e]
  | more ok e _ ih =>
    refine .next (by simp only [live,cells]; omega) ?_ (ih endSpace)
    simp [drive,e]

def Ready (d a : Nat) (s : State) :=
  s.nodes ≤ d ∧ s.bits.length + s.low = a ∧ (s.pc = .offer → s.low = 0)

theorem Ready.move (ok : Ready d a s) (e : step s = some t) : Ready d a t := by
  unfold step at e
  split at e <;> simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp [Ready] at ok ⊢; omega)

theorem Ready.fits {x : α} (ok : Ready d a s) (hx : size x ≤ P) :
    live size (s,x) ≤ d+a+2+P := by
  unfold Ready at ok
  simp only [live,cells]
  omega

/-- Interface of one local trial. 'good' can include the table and
program invariants, independent of the concrete stack representation. -/
structure Service (f : Handler α) (size : α → Nat) (a P T : Nat)
    (good : α → Prop) (act : Word → α → α) : Prop where
  fits : ∀ x, good x → size x ≤ P
  call : ∀ w : Word, w.length = a → ∀ x, good x →
    good (act w x) ∧ ∃ n, n ≤ T ∧ Call f size (a+P) (w,x) n (w,act w x)

variable {T : Nat} {good : α → Prop} {act : Word → α → α}

theorem Service.advance (h : Service f size a P T good act)
    (ok : Ready d a s) (e : step s = some t) (x : α) (hx : good x) :
    let y := (mark s).foldr act x
    good y ∧ ∃ m, m ≤ 1 + (mark s).length*T ∧
      Span (drive f) (live size) (d+a+2+P) (s,x) m (t,y) := by
  by_cases active : s.pc = .offer
  · obtain ⟨p,k,w,r⟩ := s
    change p = .offer at active
    subst p
    have zero : r = 0 := ok.2.2 rfl
    subst r
    cases k with
    | zero => contradiction
    | succ k =>
      have len : w.length = a := ok.2.1
      obtain ⟨hy,m,le,call⟩ := h.call w len x hx
      simp only [step,Option.some.injEq] at e
      subst t
      exact ⟨hy,m+1,by simp [mark]; omega,call.embed ok.1 (Nat.add_le_add (Nat.le_of_eq len) (h.fits _ hy))⟩
  · have eq : mark s = [] := by cases s with | mk p k w r => cases p <;> first | rfl | exact (active rfl).elim
    have move : drive f (s,x) = some (t,x) := by
      unfold drive
      split
      · simp_all
      · simp [e]
    rw [eq]
    exact ⟨hx,1,by simp,.next (ok.fits (h.fits x hx)) move
      (.stop ((ok.move e).fits (h.fits x hx)))⟩

theorem Service.feed (h : Service f size a P T good act)
    {ws : List Word} (trace : Trace s n t ws) (ok : Ready d a s) (x : α) (hx : good x) :
    ∃ m, m ≤ n + ws.length*T ∧
      Span (drive f) (live size) (d+a+2+P) (s,x) m (t,ws.foldr act x) := by
  induction trace generalizing x with
  | nil => exact ⟨0,Nat.zero_le _,.stop (ok.fits (h.fits _ hx))⟩
  | next e _ ih =>
    obtain ⟨hy,j,hj,u⟩ := h.advance ok e x hx
    obtain ⟨i,hi,v⟩ := ih (ok.move e) _ hy
    rw [List.length_append,Nat.add_mul,List.foldr_append]
    exact ⟨j+i,by omega,u.append v⟩

/-- All D node passes. A local call taking at most T+1 transitions
replaces one offer step. Its temporary storage is reused at every trial.
The initial node stack and all-ones word are inputs to this theorem. -/
theorem Service.total (h : Service f size a P T good act) (d : Nat) (x : α) (hx : good x) :
    ∃ m, m ≤ d*cycle a + (d*2^a)*T ∧
      Run (drive f) (start d a,x) m (start 0 a,(rounds a d).foldr act x) ∧
      ∀ j z, Run (drive f) (start d a,x) j z → j ≤ m ∧ live size z ≤ d+a+2+P := by
  have ok : Ready d a (start d a) := by simp [Ready,start,ones]
  obtain ⟨m,le,u⟩ := h.feed (schedule d a) ok x hx
  rw [visits] at le
  refine ⟨m,le,u.run,fun j z r => ?_⟩
  have low := (u.run.split rfl r).1
  exact ⟨low,u.bound r low⟩

end Trial
end URMBitRun

#print axioms URMBitRun.Span.run
#print axioms URMBitRun.Span.append
#print axioms URMBitRun.Span.bound
#print axioms URMBitRun.Trial.drive
#print axioms URMBitRun.Trial.Call.embed
#print axioms URMBitRun.Trial.Ready.move
#print axioms URMBitRun.Trial.Service.advance
#print axioms URMBitRun.Trial.Service.feed
#print axioms URMBitRun.Trial.Service.total
