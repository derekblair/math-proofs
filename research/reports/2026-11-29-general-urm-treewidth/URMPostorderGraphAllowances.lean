import URMPostorderGraphLimits

/-!
Set up the positive-fuel branch of the separator recursion. Each mark
of the guess supplies two terminal positions on the way out and one
on the way back. The extra position comes from the turn itself. Match
positions against vertices in pairs, then restore both counts. The
three allowance stacks go directly to the size-aware controller.
-/
set_option autoImplicit false

namespace URMBitRun.Graph.Allowances

inductive Mode where
  | load | extra | restore | compare | rewind (leaf : Bool) | done (leaf : Bool)
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  guess : Nat
  spent : Nat
  vertices : Nat
  positions : Nat
  pairs : Nat
  deletion : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def start (k d : Nat) : State := ⟨.load,k,0,d,0,0,0,0,0⟩

def finish (k d : Nat) : State :=
  ⟨.done (decide (d ≤ 3*k+1)),k,0,d,3*k+1,0,k,2*k,2*k⟩

def step (s : State) : Option State :=
  match s.pc with
  | .load => match s.guess with
    | 0 => some {s with pc := .restore, positions := s.positions+1}
    | k+1 => some {s with
        pc := .extra, guess := k, spent := s.spent+1, positions := s.positions+1
        deletion := s.deletion+1, left := s.left+1, right := s.right+1}
  | .extra => some {s with
      pc := .load, positions := s.positions+1, left := s.left+1, right := s.right+1}
  | .restore => match s.spent with
    | 0 => some {s with pc := .compare}
    | n+1 => some {s with spent := n, guess := s.guess+1, positions := s.positions+1}
  | .compare => match s.vertices, s.positions with
    | 0, _ => some {s with pc := .rewind true}
    | _+1, 0 => some {s with pc := .rewind false}
    | d+1, q+1 => some {s with vertices := d, positions := q, pairs := s.pairs+1}
  | .rewind b => match s.pairs with
    | 0 => some {s with pc := .done b}
    | n+1 => some {s with pairs := n, vertices := s.vertices+1, positions := s.positions+1}
  | .done _ => none

theorem halt (k d : Nat) : step (finish k d) = none := rfl

def time (k d : Nat) := 3*k + 2*min d (3*k+1) + 4

/-- Eight unary stacks and three bits for the eight modes. -/
def cells (s : State) :=
  s.guess+s.spent+s.vertices+s.positions+s.pairs+s.deletion+s.left+s.right+3

/-- One parked mark can restore two marks. Reserve the difference. -/
def credit (s : State) := cells s + s.pairs

theorem monotone (s t : State) (e : step s = some t) : credit s ≤ credit t := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq, reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp only [credit, cells, *] <;> omega)

private theorem bounded {s t : State} {n : Nat} (h : Run step s n t) :
    Span step cells (credit t) s n t ∧ credit s ≤ credit t := by
  induction h with
  | nil => exact ⟨.stop (Nat.le_add_right _ _), Nat.le_refl _⟩
  | next e _ ih =>
    have le := Nat.le_trans (monotone _ _ e) ih.2
    exact ⟨.next (Nat.le_trans (Nat.le_add_right _ _) le) e ih.1, le⟩

private theorem load (k n d q z a c : Nat) :
    Run step ⟨.load,k,n,d,q,0,z,a,c⟩ (2*k+1)
      ⟨.restore,0,n+k,d,q+2*k+1,0,z+k,a+2*k,c+2*k⟩ := by
  induction k generalizing n q z a c with
  | zero => exact .one rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, show n+(k+1) = n+1+k by omega,
      show z+(k+1) = z+1+k by omega, show q+(2*k+2) = q+2+2*k by omega,
      show a+(2*k+2) = a+2+2*k by omega, show c+(2*k+2) = c+2+2*k by omega]
    exact .next rfl (.next rfl (ih _ _ _ _ _))

private theorem restore (n k d q z a c : Nat) :
    Run step ⟨.restore,k,n,d,q,0,z,a,c⟩ (n+1)
      ⟨.compare,k+n,0,d,q+n,0,z,a,c⟩ := by
  induction n generalizing k q with
  | zero => exact .one rfl
  | succ n ih =>
    rw [show k+(n+1) = k+1+n by omega, show q+(n+1) = q+1+n by omega]
    exact .next rfl (ih _ _)

private theorem matchPairs (d q n k z a c : Nat) :
    Run step ⟨.compare,k,0,d,q,n,z,a,c⟩ (min d q+1)
      ⟨.rewind (decide (d ≤ q)),k,0,d-min d q,q-min d q,n+min d q,z,a,c⟩ := by
  induction d generalizing q n with
  | zero =>
    rw [show min 0 q = 0 by omega, decide_eq_true (Nat.zero_le q)]
    exact .one rfl
  | succ d ih =>
    cases q with
    | zero =>
      rw [show min (d+1) 0 = 0 by omega, decide_eq_false (show ¬d+1 ≤ 0 by omega)]
      exact .one rfl
    | succ q =>
      rw [show min (d+1) (q+1) = min d q+1 by omega,
        Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub,
        show n+(min d q+1) = n+1+min d q by omega,
        show decide (d+1 ≤ q+1) = decide (d ≤ q) by simp]
      exact .next rfl (ih _ _)

private theorem rewind (n k d q z a c : Nat) (b : Bool) :
    Run step ⟨.rewind b,k,0,d,q,n,z,a,c⟩ (n+1)
      ⟨.done b,k,0,d+n,q+n,0,z,a,c⟩ := by
  induction n generalizing d q with
  | zero => exact .one rfl
  | succ n ih =>
    rw [show d+(n+1) = d+1+n by omega, show q+(n+1) = q+1+n by omega]
    exact .next rfl (ih _ _)

theorem call (k d : Nat) : Run step (start k d) (time k d) (finish k d) := by
  have a := load k 0 d 0 0 0 0
  have b := restore k 0 d (2*k+1) k (2*k) (2*k)
  have c := matchPairs d (3*k+1) 0 k k (2*k) (2*k)
  simp only [Nat.zero_add] at a b c
  rw [show 2*k+1+k = 3*k+1 by omega] at b
  let m := min d (3*k+1)
  have e := rewind m k (d-m) (3*k+1-m) k (2*k) (2*k) (decide (d ≤ 3*k+1))
  rw [Nat.sub_add_cancel (show m ≤ d from Nat.min_le_left _ _),
    Nat.sub_add_cancel (show m ≤ 3*k+1 from Nat.min_le_right _ _)] at e
  rw [show time k d = (2*k+1)+(k+1)+(m+1)+(m+1) by unfold time m; omega]
  exact ((a.append b).append c).append e

theorem peak (k d : Nat) : cells (finish k d) = d+9*k+4 := by
  simp only [cells, finish]
  omega

theorem pass (k d : Nat) : Span step cells (d+9*k+4) (start k d) (time k d) (finish k d) := by
  rw [← peak k d]
  exact (bounded (call k d)).1

/-- Relabel the four output stacks. The choice and excess stacks are empty. -/
def controller (s : State) : Terminals.State × Limits.Bank :=
  (Terminals.start s.positions, fun
    | none => (s.deletion,0)
    | some true => (s.left,0)
    | some false => (s.right,0))

theorem controller_eq (k d : Nat) :
    controller (finish k d) = Limits.pack k (Terminals.start (3*k+1)) := by
  apply Prod.ext
  · rfl
  · funext c
    rcases c with _ | (_ | _) <;>
      simp [controller, finish, Limits.pack, Limits.bank, Limits.balance,
        Limits.allowance, Terminals.start]

theorem leaf_iff (k d : Nat) : (finish k d).pc = .done true ↔ d ≤ 3*k+1 := by
  simp [finish]

theorem split_iff (k d : Nat) : (finish k d).pc = .done false ↔ 3*k+1 < d := by
  simp [finish]

/-- On the nonleaf branch the terminal count is exactly the length of
the prefix selected by the separator recursion. -/
theorem launch {α : Type} (k : Nat) (U : List α) (h : (finish k U.length).pc = .done false) :
    controller (finish k U.length) =
      Limits.pack k (Terminals.start (U.take (3*k+1)).length) := by
  have large := (split_iff _ _).mp h
  rw [controller_eq, List.length_take, show min (3*k+1) U.length = 3*k+1 by omega]

end URMBitRun.Graph.Allowances

#print axioms URMBitRun.Graph.Allowances.step
#print axioms URMBitRun.Graph.Allowances.halt
#print axioms URMBitRun.Graph.Allowances.time
#print axioms URMBitRun.Graph.Allowances.cells
#print axioms URMBitRun.Graph.Allowances.monotone
#print axioms URMBitRun.Graph.Allowances.call
#print axioms URMBitRun.Graph.Allowances.peak
#print axioms URMBitRun.Graph.Allowances.pass
#print axioms URMBitRun.Graph.Allowances.controller_eq
#print axioms URMBitRun.Graph.Allowances.leaf_iff
#print axioms URMBitRun.Graph.Allowances.split_iff
#print axioms URMBitRun.Graph.Allowances.launch
