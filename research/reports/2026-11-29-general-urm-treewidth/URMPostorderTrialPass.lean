import URMPostorderTrialGrid
import URMPostorderTrialService

namespace URMBitRun.Trial

/-- A job describes the two operands and the branch rule. One dummy
operand suffices at a unary job, two suffice at a leaf. The environment
can carry both the remaining postorder script and the completed tables. -/
structure Jobs (E A B R C : Type) where
  left : E → List A
  right : E → List B
  branch : E → A → B → Nat → Option R
  put : R → C → C
  empty : C
  save : E → C → E

namespace Jobs
variable {E A B R C : Type} (jobs : Jobs E A B R C) (j h : Nat)

def proposal (e : E) := grid j h (jobs.left e) (jobs.right e) (jobs.branch e)

def add (e : E) (i : Nat) (c : C) :=
  match jobs.proposal j h e i with
  | some row => jobs.put row c
  | none => c

/-- One event, including an unconditional close at index zero.
An empty output is saved even when every proposal was rejected. -/
def event (i : Nat) (s : E × C) : E × C :=
  let c := jobs.add j h s.1 i s.2
  if i = 0 then (jobs.save s.1 c,jobs.empty) else (s.1,c)

def node (e : E) :=
  jobs.save e ((raw h (jobs.left e) (jobs.right e) (jobs.branch e)).foldr jobs.put jobs.empty)

def eval : Nat → E → E
  | 0, e => e
  | d+1, e => eval d (jobs.node h e)

/-- Only operands along the actual execution need fit. -/
def Fits : Nat → E → Prop
  | 0, _ => True
  | d+1, e => (jobs.left e).length ≤ 2^j ∧ (jobs.right e).length ≤ 2^j ∧
      Fits d (jobs.node h e)

private theorem positive (e : E) (xs : List Nat) (hn : 0 ∉ xs) :
    xs.foldr (jobs.event j h) (e,jobs.empty) =
      (e,xs.foldr (jobs.add j h e) jobs.empty) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at hn
    rw [List.foldr_cons,ih hn.2,List.foldr_cons]
    simp [event,Ne.symm hn.1]

theorem close (e : E) (l : (jobs.left e).length ≤ 2^j) (r : (jobs.right e).length ≤ 2^j) :
    (block (j+(j+h)) []).foldr (fun w => jobs.event j h (value w)) (e,jobs.empty) =
      (jobs.node h e,jobs.empty) := by
  have all : (block (j+(j+h)) []).map value = List.range (2^(j+(j+h))) := by
    simpa [value] using indices (j+(j+h)) []
  rw [← List.foldr_map,all,node,← grid_eq j h _ _ _ l r,List.foldr_filterMap]
  change _ = (jobs.save e ((List.range (2^(j+(j+h)))).foldr
    (jobs.add j h e) jobs.empty),jobs.empty)
  generalize hk : 2^(j+(j+h)) = k
  cases k with
  | zero => have := Nat.pow_pos (show 0 < 2 by decide) (n := j+(j+h)); omega
  | succ k =>
    rw [List.range_succ_eq_map,List.foldr_cons,jobs.positive j h e _ (by simp)]
    simp [event]

theorem passes (d : Nat) (e : E) (fits : jobs.Fits j h d e) :
    (rounds (j+(j+h)) d).foldr (fun w => jobs.event j h (value w)) (e,jobs.empty) =
      (jobs.eval h d e,jobs.empty) := by
  induction d generalizing e with
  | zero => rfl
  | succ d ih =>
    rw [Fits] at fits
    rw [rounds,List.foldr_append,jobs.close j h e fits.1 fits.2.1,eval,ih _ fits.2.2]

end Jobs
end URMBitRun.Trial

#print axioms URMBitRun.Trial.Jobs.event
#print axioms URMBitRun.Trial.Jobs.close
#print axioms URMBitRun.Trial.Jobs.passes
