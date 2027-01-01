import URMPostorderGraphLinks

/-!
Parallel arcs for the split network. The links stack holds the last
arc first, but the cells *within* each arc are already in order. Turn
one arc at a time, then push it onto the output, restoring the arc to
the input in lockstep if another copy is due. The last copy consumes
the arc. This restores the order of the arcs while preserving the tags,
the endpoint order and the low bit first convention.

The two supplied unary clocks give the width of an arc and the number
of *extra* copies. Each mark moves between two stacks. The input needs
no arc count. The same machine can prepend the protected terminal arcs
and then, with zero extra copies, the free bridges. Those two stacks
are supplied to the last theorem.
-/
set_option autoImplicit false

namespace URMBitRun.Graph.Copies
open Trial URMSeparator VertexCut
open Links (Tape flat)

abbrev Edge := Node × Node

def width (p : Nat) := 2*(p+2)

def block (p : Nat) (e : Edge) : Tape := Links.node p e.1 ++ Links.node p e.2

theorem block_length (p : Nat) (e : Edge) : (block p e).length = width p := by
  rw [block, List.length_append, Links.length_node, Links.length_node, width, Nat.two_mul]

def parallel (r : Nat) (es : List Edge) : List Edge :=
  es.flatMap fun e => List.replicate (r+1) e

theorem parallel_append (r : Nat) (es fs : List Edge) :
    parallel r (es ++ fs) = parallel r es ++ parallel r fs := List.flatMap_append

theorem parallel_length (r : Nat) (es : List Edge) :
    (parallel r es).length = (r+1)*es.length := by
  induction es with
  | nil => simp [parallel]
  | cons e es ih =>
    change (List.replicate (r+1) e ++ parallel r es).length = _
    rw [List.length_append, List.length_replicate, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem parallel_zero (es : List Edge) : parallel 0 es = es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (List.cons e) ih

inductive Mode where
  | check | pop | push | rewind | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  clock : Nat
  spent : Nat
  due : Nat
  used : Nat
  input : Tape
  via : Tape
  out : Tape
  deriving DecidableEq, Repr

def start (p r : Nat) (input out : Tape) : State :=
  ⟨.check, width p, 0, r, 0, input, [], out⟩

def finish (p r : Nat) (out : Tape) : State :=
  ⟨.done, width p, 0, r, 0, [], [], out⟩

def step (s : State) : Option State :=
  match s.pc with
  | .check => match s.input with
    | [] => some {s with pc := .done}
    | _::_ => some {s with pc := .pop}
  | .pop => match s.clock with
    | 0 => some {s with pc := .push}
    | c+1 => match s.input with
      | [] => none
      | z::zs => some {s with clock := c, spent := s.spent+1, input := zs, via := z::s.via}
  | .push => match s.spent with
    | 0 => match s.due with
      | 0 => some {s with pc := .rewind}
      | d+1 => some {s with pc := .pop, due := d, used := s.used+1}
    | k+1 => match s.via with
      | [] => none
      | z::zs => match s.due with
        | 0 => some {s with clock := s.clock+1, spent := k, via := zs, out := z::s.out}
        | _+1 => some {s with clock := s.clock+1, spent := k, via := zs, out := z::s.out,
                               input := z::s.input}
  | .rewind => match s.used with
    | 0 => some {s with pc := .check}
    | k+1 => some {s with due := s.due+1, used := k}
  | .done => none

theorem halt (p r : Nat) (o : Tape) : step (finish p r o) = none := rfl

/-- A truncated arc stalls as soon as a missing cell is due. -/
theorem stall (c k d u : Nat) (v o : Tape) :
    step ⟨.pop, c+1, k, d, u, [], v, o⟩ = none := rfl

/-- Four unary stacks, two bits per cell on the three data tapes and
three mode bits. -/
def cells (s : State) :=
  s.clock + s.spent + s.due + s.used + 2*(s.input.length + s.via.length + s.out.length) + 3

/-- The input check, all turns and pushes, and the rewind with its exit. -/
def cost (p r : Nat) := 1 + (r+1)*(2*width p+2) + r + 1

def time (p r n : Nat) := n * cost p r + 1

/-- The halt is the peak. A pre-existing output tail is charged separately. -/
def space (p r n : Nat) := width p + r + 2*(width p*((r+1)*n)) + 3

theorem monotone (s t : State) (e : step s = some t) : cells s ≤ cells t := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq, reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp only [cells, *, List.length_cons] <;> omega)

theorem bounded {s t : State} {n : Nat} (h : Run step s n t) : Span step cells (cells t) s n t := by
  induction h with
  | nil => exact .stop (Nat.le_refl _)
  | next e _ ih =>
    have le := ih.bound (.nil _) (Nat.zero_le _)
    exact .next (Nat.le_trans (monotone _ _ e) le) e ih

private theorem retime {s t : State} {n m : Nat} (h : Run step s n t) (e : n = m) :
    Run step s m t := e ▸ h

/-! ### One copy -/

private theorem pops (w i v o : Tape) (k d u : Nat) :
    Run step ⟨.pop, w.length, k, d, u, w ++ i, v, o⟩ (w.length+1)
      ⟨.push, 0, k+w.length, d, u, i, w.reverse ++ v, o⟩ := by
  induction w generalizing v k with
  | nil => exact .one rfl
  | cons z w ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      show k + (w.length+1) = k+1+w.length by omega]
    exact .next rfl (ih (z::v) (k+1))

/-- On the last copy only the output gets the turned word. -/
private theorem finalPush (v i o : Tape) (c u : Nat) :
    Run step ⟨.push, c, v.length, 0, u, i, v, o⟩ (v.length+1)
      ⟨.rewind, c+v.length, 0, 0, u, i, [], v.reverse ++ o⟩ := by
  induction v generalizing o c with
  | nil => exact .one rfl
  | cons z v ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      show c + (v.length+1) = c+1+v.length by omega]
    exact .next rfl (ih (z::o) (c+1))

/-- On every earlier copy the input also gets the turned word. -/
private theorem repeatPush (v i o : Tape) (c d u : Nat) :
    Run step ⟨.push, c, v.length, d+1, u, i, v, o⟩ (v.length+1)
      ⟨.pop, c+v.length, 0, d, u+1, v.reverse ++ i, [], v.reverse ++ o⟩ := by
  induction v generalizing i o c with
  | nil => exact .one rfl
  | cons z v ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      show c + (v.length+1) = c+1+v.length by omega]
    exact .next rfl (ih (z::i) (z::o) (c+1))

private theorem lastCopy (w i o : Tape) (u : Nat) :
    Run step ⟨.pop, w.length, 0, 0, u, w ++ i, [], o⟩ (2*w.length+2)
      ⟨.rewind, w.length, 0, 0, u, i, [], w ++ o⟩ := by
  have a := pops w i [] o 0 0 u
  have b := finalPush w.reverse i o 0 u
  rw [Nat.zero_add, List.append_nil] at a
  rw [List.length_reverse, Nat.zero_add, List.reverse_reverse] at b
  exact retime (a.append b) (by omega)

private theorem extraCopy (w i o : Tape) (d u : Nat) :
    Run step ⟨.pop, w.length, 0, d+1, u, w ++ i, [], o⟩ (2*w.length+2)
      ⟨.pop, w.length, 0, d, u+1, w ++ i, [], w ++ o⟩ := by
  have a := pops w i [] o 0 (d+1) u
  have b := repeatPush w.reverse i o 0 d u
  rw [Nat.zero_add, List.append_nil] at a
  rw [List.length_reverse, Nat.zero_add, List.reverse_reverse] at b
  exact retime (a.append b) (by omega)

/-! ### All copies, then all arcs -/

private theorem copies (p : Nat) (e : Edge) (i o : Tape) (r u : Nat) :
    Run step ⟨.pop, width p, 0, r, u, block p e ++ i, [], o⟩ ((r+1)*(2*width p+2))
      ⟨.rewind, width p, 0, 0, u+r, i, [], flat p (List.replicate (r+1) e) ++ o⟩ := by
  induction r generalizing o u with
  | zero =>
    have h := lastCopy (block p e) i o u
    rw [block_length] at h
    simpa [block, flat] using h
  | succ r ih =>
    have h := extraCopy (block p e) i o r u
    rw [block_length] at h
    have t := h.append (ih (block p e ++ o) (u+1))
    have split : flat p (List.replicate (r+1+1) e) ++ o =
        flat p (List.replicate (r+1) e) ++ (block p e ++ o) := by
      rw [List.replicate_succ', Links.flat_append, List.append_assoc]
      simp [flat, block]
    rw [split, show u+(r+1) = u+1+r by omega]
    exact retime t (by rw [Nat.succ_mul (r+1)]; omega)

private theorem rewind (p d u : Nat) (i o : Tape) :
    Run step ⟨.rewind, width p, 0, d, u, i, [], o⟩ (u+1)
      (start p (d+u) i o) := by
  induction u generalizing d with
  | zero => exact .one rfl
  | succ u ih =>
    rw [show d+(u+1) = d+1+u by omega]
    exact .next rfl (ih (d+1))

private theorem oneArc (p r : Nat) (e : Edge) (i o : Tape) :
    Run step (start p r (block p e ++ i) o) (cost p r)
      (start p r i (flat p (List.replicate (r+1) e) ++ o)) := by
  have first : step (start p r (block p e ++ i) o) =
      some ⟨.pop, width p, 0, r, 0, block p e ++ i, [], o⟩ := by
    have h := block_length p e
    cases he : block p e with
    | nil => rw [he, List.length_nil, width] at h; omega
    | cons => rfl
  have h := copies p e i o r 0
  have b := rewind p 0 r i (flat p (List.replicate (r+1) e) ++ o)
  rw [Nat.zero_add] at h b
  exact retime (.next first (h.append b)) (by unfold cost; omega)

private theorem consume (p r : Nat) (es : List Edge) (o : Tape) :
    Run step (start p r (flat p es) o) (time p r es.length)
      (finish p r (flat p (parallel r es.reverse) ++ o)) := by
  induction es generalizing o with
  | nil => simp only [time, List.length_nil, Nat.zero_mul]; exact .one rfl
  | cons e es ih =>
    have h := oneArc p r e (flat p es) o
    have t := ih (flat p (List.replicate (r+1) e) ++ o)
    have single : parallel r [e] = List.replicate (r+1) e := by simp [parallel]
    rw [List.reverse_cons, parallel_append, single, Links.flat_append, List.append_assoc,
      Links.flat_cons, List.length_cons]
    exact retime (h.append t) (by unfold time; rw [Nat.succ_mul]; omega)

/-- Reverse the arc order, expand the capacities, restore both clocks
and preserve the supplied output tail. -/
theorem call (p r : Nat) (es : List Edge) (o : Tape) :
    Run step (start p r (flat p es.reverse) o) (time p r es.length)
      (finish p r (flat p (parallel r es) ++ o)) := by
  simpa only [List.length_reverse, List.reverse_reverse] using consume p r es.reverse o

theorem peak (p r : Nat) (es : List Edge) (o : Tape) :
    cells (finish p r (flat p (parallel r es) ++ o)) = space p r es.length + 2*o.length := by
  simp only [cells, finish, List.length_nil, List.length_append, Links.flat_length,
    parallel_length, space, width]
  omega

theorem pass (p r : Nat) (es : List Edge) (o : Tape) :
    Span step cells (space p r es.length + 2*o.length)
      (start p r (flat p es.reverse) o) (time p r es.length)
      (finish p r (flat p (parallel r es) ++ o)) := by
  rw [← peak]
  exact bounded (call p r es o)

def eval : Nat → State → State
  | 0, s => s
  | k+1, s => eval k ((step s).getD s)

theorem eval_exact {s t : State} {n : Nat} (h : Run step s n t) : eval n s = t := by
  induction h with
  | nil => rfl
  | next e _ ih => rw [eval, e]; exact ih

def output (p r n : Nat) (i o : Tape) := (eval (time p r n) (start p r i o)).out

theorem output_eq (p r : Nat) (es : List Edge) (o : Tape) :
    output p r es.length (flat p es.reverse) o = flat p (parallel r es) ++ o := by
  rw [output, eval_exact (call p r es o)]
  rfl

/-! ### The split network -/

/-- The protected arcs preceding the links in the split network. -/
def terminals (U A C : List Nat) : List Edge :=
  A.map (fun x => (Node.source, Node.input x)) ++
    (C.map (fun x => (Node.output x, Node.sink)) ++
      (U.filter fun x => decide (x ∈ A ∨ x ∈ C)).map bridge)

theorem network_eq (adj : Nat → Nat → Bool) (U A C : List Nat) (r : Nat) :
    network adj U A C r = (free U A C).map bridge ++
      (parallel r (terminals U A C) ++ parallel r (links adj U)) := by
  have h : protectedArcs adj U A C = terminals U A C ++ links adj U := by
    simp only [protectedArcs, terminals, List.append_assoc]
  rw [network, h, ← parallel_append]
  rfl

variable {p w : Nat}

/-- Read the actual output of the links pass. The number of arcs enters
the trace length only. -/
def linkTape (es : List (Row p w)) (xs : List (BitVec p)) :=
  (Links.eval (Links.time p xs.length xs.length (links (Build.graph names es) (xs.map BitVec.toNat)).length)
    (Links.start p xs xs (Matrix.sym es xs xs))).out

theorem packet_pass (es : List (Row p w)) (xs : List (BitVec p)) (r : Nat) :
    Span step cells (space p r (links (Build.graph names es) (xs.map BitVec.toNat)).length)
      (start p r (linkTape es xs) [])
      (time p r (links (Build.graph names es) (xs.map BitVec.toNat)).length)
      (finish p r (flat p (parallel r (links (Build.graph names es) (xs.map BitVec.toNat))))) := by
  rw [linkTape, Links.links_out]
  simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.append_nil] using
    pass p r (links (Build.graph names es) (xs.map BitVec.toNat)) []

/-- The suffix comes from the packet. Given the remaining two reversed
arc stacks, prepend the protected terminals at capacity r+1 and the free
bridges at unit capacity. This states an equality of encodings. Generation
of the two supplied inputs and of the clocks is separate. -/
theorem network_pass (es : List (Row p w)) (xs : List (BitVec p)) (A C : List Nat) (r : Nat) :
    let U := xs.map BitVec.toNat
    let adj := Build.graph names es
    let fs := (free U A C).map bridge
    let ts := terminals U A C
    let suffix := output p r (links adj U).length (linkTape es xs) []
    let protectedTape := output p r ts.length (flat p ts.reverse) suffix
    output p 0 fs.length (flat p fs.reverse) protectedTape = flat p (network adj U A C r) := by
  dsimp only
  rw [output_eq, parallel_zero, output_eq, linkTape, Links.links_out, output_eq, List.append_nil,
    network_eq, Links.flat_append, Links.flat_append]

end URMBitRun.Graph.Copies

#print axioms URMBitRun.Graph.Copies.step
#print axioms URMBitRun.Graph.Copies.cells
#print axioms URMBitRun.Graph.Copies.block_length
#print axioms URMBitRun.Graph.Copies.parallel_length
#print axioms URMBitRun.Graph.Copies.parallel_zero
#print axioms URMBitRun.Graph.Copies.halt
#print axioms URMBitRun.Graph.Copies.stall
#print axioms URMBitRun.Graph.Copies.monotone
#print axioms URMBitRun.Graph.Copies.bounded
#print axioms URMBitRun.Graph.Copies.call
#print axioms URMBitRun.Graph.Copies.peak
#print axioms URMBitRun.Graph.Copies.pass
#print axioms URMBitRun.Graph.Copies.eval_exact
#print axioms URMBitRun.Graph.Copies.output_eq
#print axioms URMBitRun.Graph.Copies.network_eq
#print axioms URMBitRun.Graph.Copies.packet_pass
#print axioms URMBitRun.Graph.Copies.network_pass
