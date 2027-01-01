import URMPostorderBitRun

/-!
Reverse enumeration for the numbered solver. Use a = J+J+H bits,
low field first. A full wrap decrements the unary node counter.
Words and event lists in the specification are observations only.
-/
namespace URMBitRun.Trial

abbrev Word := List Bool

inductive Mode where
  | offer | borrow | rewind
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  nodes : Nat
  bits : Word
  low : Nat
  deriving DecidableEq, Repr

def ones (a : Nat) := List.replicate a true
def start (d a : Nat) : State := ⟨.offer,d,ones a,0⟩

def step : State → Option State
  | ⟨.offer,0,_,_⟩ => none
  | ⟨.offer,d+1,w,r⟩ => some ⟨.borrow,d+1,w,r⟩
  | ⟨.borrow,0,[],_⟩ => none
  | ⟨.borrow,d+1,[],r⟩ => some ⟨.rewind,d,[],r⟩
  | ⟨.borrow,d,false::w,r⟩ => some ⟨.borrow,d,w,r+1⟩
  | ⟨.borrow,d,true::w,r⟩ => some ⟨.rewind,d,false::w,r⟩
  | ⟨.rewind,d,w,0⟩ => some ⟨.offer,d,w,0⟩
  | ⟨.rewind,d,w,r+1⟩ => some ⟨.rewind,d,true::w,r⟩

def cells (s : State) := s.nodes + s.bits.length + s.low + 2

theorem step_space (s t : State) (e : step s = some t) : cells t ≤ cells s := by
  unfold step at e
  split at e <;> simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp only [cells,List.length_cons]; omega)

theorem peak {d a n : Nat} {s : State} (h : Run step (start d a) n s) :
    cells s ≤ d+a+2 := by
  simpa [cells,start,ones] using h.conserve cells step_space

/-- Add a logical observation on entry to a trial. No tape accumulates
the list. Its head is the LAST observation, for use with a right fold. -/
def mark : State → List Word
  | ⟨.offer,_+1,w,_⟩ => [w]
  | _ => []

inductive Trace : State → Nat → State → List Word → Prop where
  | nil (s : State) : Trace s 0 s []
  | next {s t u : State} {n : Nat} {xs : List Word} :
      step s = some t → Trace t n u xs → Trace s (n+1) u (xs ++ mark s)

variable {s t u : State} {n m : Nat} {xs ys : List Word}

theorem Trace.run (h : Trace s n t xs) : Run step s n t := by
  induction h with
  | nil => exact .nil _
  | next e _ ih => exact .next e ih

theorem Trace.single (h : step s = some t) : Trace s 1 t (mark s) := .next h (.nil _)

theorem Trace.append (f : Trace s n t xs) (g : Trace t m u ys) :
    Trace s (n+m) u (ys ++ xs) := by
  induction f with
  | nil => simpa using g
  | next e _ ih => rw [Nat.succ_add, ← List.append_assoc]; exact .next e (ih g)

theorem restore (d r : Nat) (w : Word) :
    Trace ⟨.rewind,d,w,r⟩ (r+1) ⟨.offer,d,ones r ++ w,0⟩ [] := by
  induction r generalizing w with
  | zero => exact .single rfl
  | succ r ih =>
    have h := ih (true::w)
    rw [show ones (r+1) ++ w = ones r ++ (true::w) by
      rw [ones, List.replicate_succ', List.append_assoc]; rfl]
    exact .next rfl h

/-- High bits fix the block. Lower bits vary first in unsigned order. -/
def block : Nat → Word → List Word
  | 0, high => [high]
  | n+1, high => block n (false::high) ++ block n (true::high)

def ticks : Nat → Nat
  | 0 => 1
  | n+1 => ticks n + (n+2) + ticks n + 1

theorem ticks_eq (n : Nat) : ticks n + n + 4 = 5 * 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ticks,Nat.pow_succ,← Nat.mul_assoc]; omega

theorem block_run (d n : Nat) (w : Word) :
    Trace ⟨.offer,d+1,ones n ++ w,0⟩ (ticks n) ⟨.borrow,d+1,w,n⟩ (block n w) := by
  induction n generalizing w with
  | zero => exact .single rfl
  | succ n ih =>
    have high := ih (true::w)
    have reset : Trace ⟨.borrow,d+1,true::w,n⟩ (n+2)
        ⟨.offer,d+1,ones n ++ (false::w),0⟩ [] :=
      .next rfl (restore _ _ _)
    have lo := (high.append reset).append (ih (false::w))
    have last : Trace ⟨.borrow,d+1,false::w,n⟩ 1 ⟨.borrow,d+1,w,n+1⟩ [] := .single rfl
    have both := lo.append last
    rw [show ones (n+1) ++ w = ones n ++ (true::w) by
      rw [ones,List.replicate_succ',List.append_assoc]; rfl]
    simpa only [ticks,block,List.nil_append] using both

def rounds (a : Nat) : Nat → List Word
  | 0 => []
  | d+1 => rounds a d ++ block a []

def cycle (a : Nat) := ticks a + (a+2)

theorem cycle_eq (a : Nat) : cycle a + 2 = 5 * 2^a := by
  have := ticks_eq a
  unfold cycle
  omega

theorem schedule (d a : Nat) :
    Trace (start d a) (d*cycle a) (start 0 a) (rounds a d) := by
  induction d with
  | zero => rw [Nat.zero_mul]; exact .nil _
  | succ d ih =>
    have body := block_run d a []
    rw [List.append_nil] at body
    have endStep : Trace ⟨.borrow,d+1,[],a⟩ (a+2) (start d a) [] := by
      have h := restore d a []
      rw [List.append_nil] at h
      exact .next rfl h
    rw [Nat.succ_mul,Nat.add_comm (d*cycle a)]
    simpa only [start,cycle,rounds,List.nil_append] using (body.append endStep).append ih

end URMBitRun.Trial

#print axioms URMBitRun.Trial.step
#print axioms URMBitRun.Trial.peak
#print axioms URMBitRun.Trial.Trace.run
#print axioms URMBitRun.Trial.block_run
#print axioms URMBitRun.Trial.cycle_eq
#print axioms URMBitRun.Trial.schedule
