import URMPostorderGates

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

inductive Mode where
  | look | erase | fill
  deriving DecidableEq

inductive Op where
  | beginRow | compare | select | restore | endRow | advance | rewind | turn
  deriving DecidableEq

def opcode : Op → Fin 8
  | .beginRow => 0
  | .compare => 1
  | .select => 2
  | .restore => 3
  | .endRow => 4
  | .advance => 5
  | .rewind => 6
  | .turn => 7

theorem opcode_injective : Function.Injective opcode := by
  intro i j
  cases i <;> cases j <;> decide

structure State where
  file : List Bool
  key : List Bool
  saved : List (Bool × Bool) := []
  back : List Bool := []
  hits : List Bool := []
  pins : List Bool := []
  used : Bool := false
  equal : Bool := true
  hit : Bool := false
  taken : Bool := false

def pick (m : Mode) (used equal taken : Bool) : Bool :=
  match m with
  | .fill => !used && !taken
  | _ => used && equal

def changeBit (m : Mode) (hit old new : Bool) : Bool :=
  if hit then match m with
    | .erase => false
    | .fill => new
    | .look => old
  else old

/-- Each step touches only stack tops and Boolean registers.
The correlated pair stack stands for two synchronized bit stacks. -/
def step (m : Mode) (s : State) : Op → Option State
  | .beginRow => match s.file with
    | a::xs => some {s with file := xs, used := a, equal := true}
    | _ => none
  | .compare => match s.file,s.key with
    | a::xs,b::ys => some {s with
        file := xs, key := ys, saved := (a,b)::s.saved,
        equal := s.equal && (a == b)}
    | _,_ => none
  | .select =>
    let h := pick m s.used s.equal s.taken
    some {s with hit := h, hits := h::s.hits, taken := s.taken || h}
  | .restore => match s.saved with
    | (a,b)::xs => some {s with
        file := changeBit m s.hit a b :: s.file,
        key := b::s.key, saved := xs}
    | _ => none
  | .endRow => some {s with file := changeBit m s.hit s.used true :: s.file}
  | .advance => match s.file with
    | a::xs => some {s with file := xs, back := a::s.back}
    | _ => none
  | .rewind => match s.back with
    | a::xs => some {s with file := a::s.file, back := xs}
    | _ => none
  | .turn => match s.hits with
    | a::xs => some {s with pins := a::s.pins, hits := xs}
    | _ => none

def run (m : Mode) : List Op → State → Option State
  | [],s => some s
  | x::xs,s => (step m s x).bind (run m xs)

theorem append_run (m : Mode) (xs ys : List Op) (s : State) :
    run m (xs ++ ys) s = (run m xs s).bind (run m ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,run,Option.bind_assoc,ih]

def cross (p : ℕ) : List Op :=
  List.replicate p .compare ++ .select :: List.replicate p .restore

def row (p : ℕ) : List Op :=
  .beginRow :: (cross p ++ .endRow :: List.replicate (1+p) .advance)

def rows (p : ℕ) : ℕ → List Op
  | 0 => []
  | b+1 => row p ++ rows p b

def code (p b : ℕ) : List Op :=
  rows p b ++ List.replicate (b*(1+p)) .rewind ++ List.replicate b .turn

theorem clocks (p b : ℕ) : (code p b).length = b*(4*p+6) := by
  have h : (rows p b).length = b*(3*p+4) := by
    induction b with
    | zero => simp [rows]
    | succ b ih =>
      simp only [rows,row,cross,List.length_append,List.length_cons,List.length_replicate,ih]
      ring
  simp only [code,List.length_append,List.length_replicate,h]
  ring

/-- Six register bits include two for the mode. Each instruction
consumed pays for any new stack cell, even during an update. -/
def cells (s : State) := s.file.length + s.key.length + 2*s.saved.length +
  s.back.length + s.hits.length + s.pins.length + 6

theorem step_cells {m : Mode} {s z : State} {x : Op} (h : step m s x = some z) :
    cells z ≤ cells s + 1 := by
  cases x <;> simp only [step] at h <;> try split at h
  all_goals simp only [Option.some.injEq,reduceCtorEq] at h
  all_goals subst z; simp_all [cells]; omega

theorem prefix_cells {m : Mode} {s z : State} {xs : List Op}
    (h : run m xs s = some z) (ys : List Op) :
    cells z + 3*ys.length ≤ cells s + 3*(xs ++ ys).length := by
  induction xs generalizing s with
  | nil => simp only [run,Option.some.injEq] at h; cases h; exact le_rfl
  | cons x xs ih =>
    rw [run] at h
    obtain ⟨u,hu,k⟩ := Option.bind_eq_some_iff.mp h
    have one := step_cells hu
    have rest := ih k
    rw [List.cons_append,List.length_cons]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.opcode_injective
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.append_run
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.clocks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.step_cells
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.prefix_cells
