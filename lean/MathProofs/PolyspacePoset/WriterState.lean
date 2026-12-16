import MathProofs.PolyspacePoset.BoundedRun

/-! Connect the finite writer to the running interpreter. Only
generation of the raw prefix tree from a valid argument is left
as a single external operation. Neither the data tape nor the
suspended instructions are supplied to that operation. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

def packetFor (n : ℕ) (q : Strip) : Chunk (shape n) :=
  if q.isEmpty then mainPacket (shape n)
  else expand (takeTask (shape n) q.reverse).1

def sourceFor (n : ℕ) (q : Strip) := raw (packetFor n q)

def sourceBound (n : ℕ) := 2*(rootSize n+stepSize n)+(rootBound n+childBound n)

theorem source_poly : Poly sourceBound :=
  ((Poly.const 2).mul (poly_rootSize.add poly_stepSize)).add (root_poly.add child_poly)

theorem issue_eq (n : ℕ) (q : Strip) :
    (producer n).issue q = (emit (packetFor n q)).reverse := by
  unfold packetFor producer supply
  dsimp only
  split <;> rfl

theorem child_packet {n : ℕ} (r : Request (shape n)) :
    packetFor n (putTask r).reverse = expand r := by
  have e : (putTask r).reverse.isEmpty = false := by cases r <;> simp [putTask]
  have t := putTask_tail r []
  rw [List.append_nil] at t
  simp only [packetFor,e,Bool.false_eq_true,ite_false,List.reverse_reverse,t]

theorem source_size {n : ℕ} {q : Strip} (ok : (producer n).valid q) :
    (sourceFor n q).length ≤ sourceBound n := by
  have cap : n*n+rootSize n ≤ dataLimit n := by unfold dataLimit; omega
  have len := (port_sizes (p := shape n) cap ok).2
  change ((producer n).issue q).length ≤ _ at len
  rw [issue_eq,List.length_reverse] at len
  have g : cells (packetFor n q) ≤ rootSize n+stepSize n := by
    rcases ok with rfl|⟨r,a,_,rfl⟩
    · exact (small_root (shape n)).1.trans (Nat.le_add_right ..)
    · rw [child_packet]
      exact (small_step a).1.trans (Nat.le_add_left ..)
  exact (raw_length _).trans (Nat.add_le_add (Nat.mul_le_mul_left 2 g) len)

inductive State
  | run (s : Heads)
  | print (t : Script) (d : Strip) (w : Writer)

def requestOf : State → Option Strip
  | .run s => port s
  | .print .. => none

def stroke (gen : Strip → Source) : State → State
  | .run s =>
    match port s with
    | none => .run (move (fun _ => []) s)
    | some q => .print s.todo.tail s.data (beginWrite (gen q))
  | .print t d w =>
    if w.phase = .stop then .run (feeding t w.output d)
    else .print t d (writeMove w)

/-- Four bits per stack symbol, including the temporary stacks,
and eight bits for the active control and phase. -/
def stateBits : State → ℕ
  | .run s => 4*slots s+8
  | .print t d w => 4*(t.length+d.length+writerSlots w)+8

def runtime (n : ℕ) : System State where
  step := stroke (sourceFor n)
  size := stateBits
  legal s := ∀ q, requestOf s = some q → (producer n).valid q

def controller (n : ℕ) : System Heads where
  step := move (producer n).issue
  size := slots
  legal := Allowed (producer n)

theorem exchange {s : Heads} {q : Strip} (h : port s = some q) (f : Strip → Script) :
    move f s = feeding s.todo.tail (f q) s.data := by
  rcases s with ⟨_|⟨o,t⟩,_|⟨j,w⟩,l,r,_|_⟩ <;> try contradiction
  all_goals cases o <;> try contradiction
  cases h
  rfl

end PolyspacePoset.Store.Physical
