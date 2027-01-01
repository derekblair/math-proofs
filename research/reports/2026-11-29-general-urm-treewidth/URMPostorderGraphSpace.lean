import URMPostorderGraphCut

/-!
Peak data storage, including the tapes saved by return sites.
A return site with reserve b must work with *every* tuple of returned
tapes, with just b plus the cells of that tuple available. Thus a
transfer into a subroutine cannot spend the same space on its own
arguments and on saved words. One cell covers a two-bit tape symbol
or one unary mark. Finite control is separate.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Residual
open Links (Tape)
open URMSeparator.VertexCut (Node)

def weight : Query → Nat
  | .cross xs => xs.length
  | .pair x y => x.length+y.length

/-- The reserve is a proof index. It never enters the transition function. -/
inductive Held : Nat → Code → Prop where
  | move {n all w} {i a b : Tape} {k : Tape → Tape → Tape → Code} (d : Nat) (le : d+i.length+a.length+b.length ≤ n)
      (ret : ∀ i a b : Tape, Held (d+i.length+a.length+b.length) (k i a b)) :
      Held n (.move all w i a b k)
  | test {n} {x y : Tape} {k : Bool → Tape → Tape → Code} (d : Nat) (le : d+x.length+y.length ≤ n)
      (ret : ∀ e (x y : Tape), Held (d+x.length+y.length) (k e x y)) :
      Held n (.test x y k)
  | turn {n} {i o : Tape} {k : Tape → Code} (d : Nat) (le : d+i.length+o.length ≤ n)
      (ret : ∀ v : Tape, Held (d+v.length) (k v)) : Held n (.turn i o k)
  | member {n} {x xs via : Tape} {b} {k : Bool → Tape → Tape → Code} (d : Nat) (le : d+x.length+xs.length+via.length ≤ n)
      (ret : ∀ e (x xs : Tape), Held (d+x.length+xs.length) (k e x xs)) :
      Held n (.member x xs via b k)
  | seek {n} {es via : Tape} {q} {k : Bool → Tape → Tape → Tape → Query → Code} (d : Nat) (le : d+es.length+via.length+weight q ≤ n)
      (ret : ∀ e (x y u : Tape) q, Held (d+x.length+y.length+u.length+weight q) (k e x y u q)) :
      Held n (.seek es via q k)
  | walk {n} {todo xs h sink : Tape} {k : Bool → Tape → Tape → Tape → Tape → Code} (d : Nat) (le : d+todo.length+xs.length+h.length+sink.length ≤ n)
      (ret : ∀ e (u v a b : Tape), Held (d+u.length+v.length+a.length+b.length) (k e u v a b)) :
      Held n (.walk todo xs h sink k)
  | back {n} {x h p : Tape} {k : Tape → Tape → Code} (d : Nat) (le : d+x.length+h.length+p.length ≤ n)
      (ret : ∀ x p : Tape, Held (d+x.length+p.length) (k x p)) : Held n (.back x h p k)
  | push {n} {es p : Tape} {k : Tape → Code} (d : Nat) (le : d+es.length+p.length ≤ n)
      (ret : ∀ v : Tape, Held (d+v.length) (k v)) : Held n (.push es p k)
  | round {n} {es src sink : Tape} {r} (le : es.length+src.length+sink.length+r ≤ n) :
      Held n (.round es src sink r)
  | drain {n r} {xs : Tape} (le : xs.length+r ≤ n) : Held n (.drain r xs)
  | done {n yes} {side : Tape} (le : side.length ≤ n) : Held n (.done yes side)

variable {n m : Nat} {s : Code}

theorem Held.more (h : Held m s) (le : m ≤ n) : Held n s := by
  cases h with
  | round a => exact .round (Nat.le_trans a le)
  | drain a => exact .drain (Nat.le_trans a le)
  | done a => exact .done (Nat.le_trans a le)
  | move d a ret => exact .move d (Nat.le_trans a le) ret
  | test d a ret => exact .test d (Nat.le_trans a le) ret
  | turn d a ret => exact .turn d (Nat.le_trans a le) ret
  | member d a ret => exact .member d (Nat.le_trans a le) ret
  | seek d a ret => exact .seek d (Nat.le_trans a le) ret
  | walk d a ret => exact .walk d (Nat.le_trans a le) ret
  | back d a ret => exact .back d (Nat.le_trans a le) ret
  | push d a ret => exact .push d (Nat.le_trans a le) ret

private theorem taking {i : Tape} {k : Tape → Tape → Code} (d : Nat)
    (le : d+i.length ≤ n)
    (ret : ∀ x u : Tape, Held (d+x.length+u.length) (k x u)) :
    Held n (take i k) :=
  .move d le fun i a b => (ret a i).more (by omega)

private theorem putting {x a : Tape} {k : Tape → Code} (d : Nat)
    (le : d+x.length+a.length ≤ n)
    (ret : ∀ a : Tape, Held (d+a.length) (k a)) : Held n (put x a k) :=
  .move d le fun i a b => (ret a).more (by omega)

private theorem copying {x a : Tape} {k : Tape → Tape → Code} (d : Nat)
    (le : d+x.length+a.length ≤ n)
    (ret : ∀ x a : Tape, Held (d+x.length+a.length) (k x a)) : Held n (dup x a k) :=
  .move d le fun i a b => (ret a b).more (by omega)

private theorem clearing {x : Tape} {k : Code} (d : Nat)
    (le : d+x.length ≤ n) (ret : Held d k) : Held n (clear x k) :=
  .move d le fun i a b => ret.more (by omega)

private theorem probing {x y : Tape} {q : Query} {k : Bool → Tape → Tape → Query → Code}
    (d : Nat) (le : d+x.length+y.length+weight q ≤ n)
    (ret : ∀ b (x y : Tape) q, Held (d+x.length+y.length+weight q) (k b x y q)) :
    Held n (probe x y q k) := by
  cases q with
  | cross xs =>
    change d+x.length+y.length+xs.length ≤ n at le
    refine .member (d+y.length) (by simp only [List.length_nil]; omega) ?_
    intro a x vs
    refine .member (d+x.length) (by simp only [List.length_nil]; omega) ?_
    intro b y us
    exact ret (a && !b) x y (.cross us)
  | pair u v =>
    change d+x.length+y.length+(u.length+v.length) ≤ n at le
    refine .test (d+y.length+v.length) (by omega) ?_
    intro a x u
    refine .test (d+x.length+u.length) (by omega) ?_
    intro b y v
    exact (ret _ _ _ (.pair u v)).more (by simp only [weight]; omega)

private theorem scanning {es via : Tape} {q : Query}
    {k : Bool → Tape → Tape → Tape → Query → Code} (d : Nat)
    (le : d+es.length+via.length+weight q ≤ n)
    (ret : ∀ e (x y u : Tape) q, Held (d+x.length+y.length+u.length+weight q) (k e x y u q)) :
    Held n (scan es via q k) := by
  unfold scan
  split
  · refine .turn (d+weight q) (by simp only [List.length_nil]; omega) ?_
    intro t
    exact (ret false [] [] t q).more (by simp only [List.length_nil]; omega)
  refine taking (d+via.length+weight q) (by omega) ?_
  intro x ts
  refine taking (d+via.length+weight q+x.length) (by omega) ?_
  intro y rest
  refine probing (d+via.length+rest.length) (by omega) ?_
  intro found x y q
  split
  · refine .turn (d+x.length+y.length+weight q) (by omega) ?_
    intro t
    exact (ret _ _ _ _ _).more (by omega)
  · refine putting (d+y.length+rest.length+weight q) (by omega) ?_
    intro u
    refine putting (d+rest.length+weight q) (by omega) ?_
    intro v
    exact .seek d (by omega) ret

private theorem discovering {todo xs h sink : Tape} {k : Bool → Tape → Tape → Tape → Tape → Code}
    (d : Nat) (le : d+todo.length+xs.length+h.length+sink.length ≤ n)
    (ret : ∀ e (u v a b : Tape), Held (d+u.length+v.length+a.length+b.length) (k e u v a b)) :
    Held n (discover todo xs h sink k) := by
  refine .seek (d+h.length+sink.length) (by simp only [weight,List.length_nil]; omega) ?_
  intro found x y rest q
  cases q with
  | pair => exact .done (Nat.zero_le _)
  | cross vs =>
    simp only [weight]
    split
    · exact (ret _ _ _ _ _).more (by omega)
    · refine .test (d+h.length+x.length+rest.length+vs.length) (by omega) ?_
      intro hit y z
      refine copying (d+h.length+x.length+rest.length+z.length) (by omega) ?_
      intro y vs
      refine putting (d+x.length+rest.length+z.length+vs.length) (by omega) ?_
      intro u
      refine putting (d+rest.length+z.length+vs.length) (by omega) ?_
      intro h
      split
      · exact (ret _ _ _ _ _).more (by omega)
      · exact .walk d (by omega) ret

private theorem tracing {x h p : Tape} {k : Tape → Tape → Code} (d : Nat)
    (le : d+x.length+h.length+p.length ≤ n)
    (ret : ∀ x p : Tape, Held (d+x.length+p.length) (k x p)) :
    Held n (tracePath x h p k) := by
  unfold tracePath
  split
  · exact (ret _ _).more (by omega)
  refine taking (d+x.length+p.length) (by omega) ?_
  intro a ts
  refine taking (d+x.length+p.length+a.length) (by omega) ?_
  intro b rest
  refine .test (d+p.length+a.length+rest.length) (by omega) ?_
  intro hit b t
  split
  · refine clearing (d+p.length+a.length+rest.length+b.length) (by omega) ?_
    refine putting (d+a.length+rest.length) (by omega) ?_
    intro v
    refine copying (d+rest.length) (by omega) ?_
    intro x path
    exact .back d (by omega) ret
  · refine clearing (d+p.length+rest.length+b.length+t.length) (by omega) ?_
    refine clearing (d+p.length+rest.length+t.length) (by omega) ?_
    exact .back d (by omega) ret

private theorem augmenting {es p : Tape} {k : Tape → Code} (d : Nat)
    (le : d+es.length+p.length ≤ n)
    (ret : ∀ v : Tape, Held (d+v.length) (k v)) : Held n (augment es p k) := by
  unfold augment
  split
  · exact (ret _).more (by omega)
  refine taking (d+es.length) le ?_
  intro x ts
  refine taking (d+es.length+x.length) (by omega) ?_
  intro y rest
  refine .seek (d+rest.length) (by simp only [weight,List.length_nil]; omega) ?_
  intro _ a b es q
  cases q with
  | cross => exact .done (Nat.zero_le _)
  | pair x y =>
    simp only [weight]
    refine clearing (d+rest.length+b.length+es.length+x.length+y.length) (by omega) ?_
    refine clearing (d+rest.length+es.length+x.length+y.length) (by omega) ?_
    refine putting (d+rest.length+y.length) (by omega) ?_
    intro u
    refine putting (d+rest.length) (by omega) ?_
    intro v
    exact .push d (by omega) ret

private theorem searching {es src sink : Tape} {r : Nat}
    (le : es.length+src.length+sink.length+r ≤ n) : Held n (search es src sink r) := by
  refine copying (src.length+sink.length+r) (by simp only [List.length_nil]; omega) ?_
  intro es todo
  refine copying (sink.length+r+es.length+todo.length) (by simp only [List.length_nil]; omega) ?_
  intro src xs
  refine .walk (r+es.length+src.length) (by simp only [List.length_nil]; omega) ?_
  intro hit rest xs hist sink
  refine clearing (r+es.length+src.length+xs.length+hist.length+sink.length) (by omega) ?_
  split
  · refine clearing (src.length+xs.length+hist.length+sink.length+r) (by omega) ?_
    refine clearing (src.length+xs.length+sink.length+r) (by omega) ?_
    refine clearing (xs.length+sink.length+r) (by omega) ?_
    exact clearing (xs.length+r) (by omega) (.drain (Nat.le_refl _))
  · refine clearing (r+es.length+src.length+hist.length+sink.length) (by omega) ?_
    cases r with
    | zero =>
      refine clearing (src.length+hist.length+sink.length) (by omega) ?_
      refine clearing (src.length+sink.length) (by omega) ?_
      refine clearing sink.length (by omega) ?_
      exact clearing 0 (by omega) (.done (Nat.zero_le _))
    | succ r =>
      refine copying (r+es.length+src.length+hist.length) (by simp only [List.length_nil]; omega) ?_
      intro sink target
      refine .back (r+es.length+src.length+sink.length) (by simp only [List.length_nil]; omega) ?_
      intro root path
      refine clearing (r+es.length+src.length+sink.length+path.length) (by omega) ?_
      refine .push (r+src.length+sink.length) (by omega) ?_
      intro v
      exact .round (by omega)

open Port (State)

inductive Stored : Nat → State Code → Prop where
  | ready {n c s} (d : Nat) (le : c+d ≤ n) (h : Held d s) : Stored n (.ready c s)
  | read {n c j all w} {i v a b : Tape} {k : Tape → Tape → Tape → Code} (d : Nat)
      (le : c+j+d+i.length+v.length+a.length+b.length ≤ n)
      (ret : ∀ i a b : Tape, Held (d+i.length+a.length+b.length) (k i a b)) :
      Stored n (.read c j all w i v a b k)
  | write {n c j all w} {i v a b : Tape} {k : Tape → Tape → Tape → Code} (d : Nat)
      (le : c+j+d+i.length+v.length+a.length+b.length ≤ n)
      (ret : ∀ i a b : Tape, Held (d+i.length+a.length+b.length) (k i a b)) :
      Stored n (.write c j all w i v a b k)
  | check {n c e} {x y u v : Tape} {k : Bool → Tape → Tape → Code} (d : Nat)
      (le : c+d+x.length+y.length+u.length+v.length ≤ n)
      (ret : ∀ e (x y : Tape), Held (d+x.length+y.length) (k e x y)) :
      Stored n (.check c e x y u v k)
  | restore {n c e} {x y u v : Tape} {k : Bool → Tape → Tape → Code} (d : Nat)
      (le : c+d+x.length+y.length+u.length+v.length ≤ n)
      (ret : ∀ e (x y : Tape), Held (d+x.length+y.length) (k e x y)) :
      Stored n (.restore c e x y u v k)

private theorem turnNext {i o : Tape} {k : Tape → Code} (d : Nat) (le : d+i.length+o.length ≤ n)
    (ret : ∀ v : Tape, Held (d+v.length) (k v)) :
    Held n (if i.isEmpty then k o else
      .move false .once i o [] fun t v _ => .turn t v k) := by
  split
  · exact (ret _).more (by omega)
  exact .move d le fun _ _ _ => .turn d (by omega) ret

private theorem memberNext {x xs via : Tape} {b : Bool} {k : Bool → Tape → Tape → Code}
    (d : Nat) (le : d+x.length+xs.length+via.length ≤ n)
    (ret : ∀ e (x xs : Tape), Held (d+x.length+xs.length) (k e x xs)) :
    Held n (if xs.isEmpty then .turn via [] (k b x) else
      take xs fun y rest => .test x y fun a x y =>
      put y via fun v => .member x rest v (b || a) k) := by
  split
  · exact .turn (d+x.length) (by simp only [List.length_nil]; omega) (ret b x)
  refine taking (d+x.length+via.length) (by omega) ?_
  intro y rest
  refine .test (d+via.length+rest.length) (by omega) ?_
  intro a x y
  refine putting (d+rest.length+x.length) (by omega) ?_
  intro v
  exact .member d (by omega) ret

variable {u v : State Code}

private theorem startOp {c : Nat} (le : c+m ≤ n) (h : Held m s)
    (e : step (.ready c s) = some v) : Stored (n+2) v := by
  cases h with
  | move d a k =>
    cases e
    exact .read d (by simp only [List.length_nil]; omega) k
  | test d a k =>
    cases e
    exact .check d (by simp only [List.length_nil]; omega) k
  | turn d a k =>
    cases e
    exact .ready m (by omega) (turnNext d a k)
  | member d a k =>
    cases e
    exact .ready m (by omega) (memberNext d a k)
  | seek d a k =>
    cases e
    exact .ready m (by omega) (scanning d a k)
  | walk d a k =>
    cases e
    exact .ready m (by omega) (discovering d a k)
  | back d a k =>
    cases e
    exact .ready m (by omega) (tracing d a k)
  | push d a k =>
    cases e
    exact .ready m (by omega) (augmenting d a k)
  | round a =>
    cases e
    exact .ready m (by omega) (searching a)
  | @drain _ r xs a =>
    cases r <;> cases e
    · exact .ready m (by omega) (.done a)
    · exact .ready m (by omega) (.drain (by omega))
  | done a => contradiction

/-- One write can duplicate one cell and advance the unary clock. -/
theorem advance (h : Stored n u) (e : step u = some v) : Stored (n+2) v := by
  cases h with
  | ready d a k => exact startOp a k e
  | @read c j all w i via x y k d a ret =>
    cases all <;> cases c <;> cases i <;> cases e
    all_goals first
      | exact .write d (by simp only [List.length_cons,List.length_nil] at *; omega) ret
      | exact .read d (by simp only [List.length_cons] at *; omega) ret
  | @write c j all w i via x y k d a ret =>
    cases via with
    | nil =>
      cases e
      exact .ready (d+i.length+x.length+y.length) (by omega) (ret i x y)
    | cons z zs =>
      cases e
      cases all <;> cases w <;>
        exact .write d (by simp [Port.send] at *; omega) ret
  | @check c eq x y a b k d le ret =>
    cases x <;> cases y <;> cases e
    · exact .restore d (by omega) ret
    · exact .check d (by simp only [List.length_cons] at *; omega) ret
  | @restore c eq x y a b k d le ret =>
    cases a <;> cases b <;> cases e
    · exact .ready (d+x.length+y.length) (by omega) (ret eq x y)
    · exact .restore d (by simp only [List.length_cons] at *; omega) ret

theorem growth (h : Stored n u) (run : Run step u m v) : Stored (n+2*m) v := by
  induction run generalizing n with
  | nil => exact h
  | @next _ _ _ j e _ ih =>
    rw [show n+2*(j+1) = n+2+2*j by omega]
    exact ih (advance h e)

def data (p M r : Nat) := p+2+(2*(p+2))*M+(p+2)+(p+2)+r

theorem initial_space (p r : Nat) (es : List Edge) :
    Stored (data p es.length r)
      (initial p r (Links.flat p es) (Links.node p .source) (Links.node p .sink)) := by
  refine .ready ((2*(p+2))*es.length+(p+2)+(p+2)+r) (by unfold data; omega) (.round ?_)
  rw [Links.flat_length,Links.length_node,Links.length_node]
  exact Nat.le_refl _

theorem Stored.more (h : Stored m u) (le : m ≤ n) : Stored n u := by
  cases h with
  | ready d a k => exact .ready d (Nat.le_trans a le) k
  | read d a k => exact .read d (Nat.le_trans a le) k
  | write d a k => exact .write d (Nat.le_trans a le) k
  | check d a k => exact .check d (Nat.le_trans a le) k
  | restore d a k => exact .restore d (Nat.le_trans a le) k

/-- Every prefix, including the halted state, fits the same budget. -/
theorem peak {p r : Nat} {es : List Edge} (h : Valid p es)
    (run : Run step (initial p r (Links.flat p es) (Links.node p .source)
      (Links.node p .sink)) m v) :
    Stored (data p es.length r + 2*time p es.length r) v := by
  obtain ⟨j,le,full⟩ := pass h r
  have t := (full.split (halt _ _) run).1
  exact (growth (initial_space _ _ _) run).more (by omega)

end URMBitRun.Graph.Residual

#print axioms URMBitRun.Graph.Residual.Held.more
#print axioms URMBitRun.Graph.Residual.advance
#print axioms URMBitRun.Graph.Residual.growth
#print axioms URMBitRun.Graph.Residual.initial_space
#print axioms URMBitRun.Graph.Residual.peak
