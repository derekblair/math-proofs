import URMPostorderGraphDictionary

/-!
Produce the directed query word from two names held in dictionary
format and answer it on the endpoint columns. A register stores a
name as the dictionary does: every bit doubled, low bit on top.
Popping both registers in lockstep and pushing the pair of first
components leaves the high bit of each name on top of the query,
which is the column order. The probe restores the query. Popping it
in lockstep and pushing doubled bits back restores both registers.
The pass charges the formation, the probe and the restoration. The
registers must have equal length or the formation stalls.
-/
namespace URMBitRun.Graph.Query
open Trial URMSeparator
variable {p w : Nat}

abbrev Tape := Probe.Tape

inductive Mode where
  | form | ask | restore | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  left : Tape
  right : Tape
  probe : Probe.State
  deriving DecidableEq, Repr

def start (m : Nat) (x y : BitVec p) (xs : Tape) : State :=
  ⟨.form, Dict.entry x, Dict.entry y, Probe.start m [] xs⟩

/-- Both registers hold their names again and the query is spent. -/
def finish (m : Nat) (x y : BitVec p) (xs : Tape) (b : Bool) : State :=
  ⟨.done, Dict.entry x, Dict.entry y, ⟨.done,m,0,[],[],xs,[],true,b⟩⟩

def step (s : State) : Option State :=
  match s.pc with
  | .form => match s.left, s.right with
    | (a,_)::xs, (b,_)::ys =>
      some ⟨.form,xs,ys,{s.probe with query := (a,b) :: s.probe.query}⟩
    | [], [] => some {s with pc := .ask}
    | _, _ => none
  | .ask => match Probe.step s.probe with
    | some t => some ⟨.ask,s.left,s.right,t⟩
    | none => if s.probe.pc = .done then some {s with pc := .restore} else none
  | .restore => match s.probe.query with
    | (a,b)::q => some ⟨.restore,(a,a) :: s.left,(b,b) :: s.right,{s.probe with query := q}⟩
    | [] => some {s with pc := .done}
  | .done => none

/-- Two bits per register or tape symbol, the probe's own cells and two mode bits. -/
def cells (s : State) := Probe.cells s.probe + 2*(s.left.length + s.right.length) + 2

/-- Formation and restoration move one bit per register and step. -/
def time (m p : Nat) := 2*p + Probe.time m p + 3

/-- Both registers and the complete query are live at the halt. -/
def space (m p : Nat) := Probe.space m p + 4*p + 2

theorem halt (m : Nat) (x y : BitVec p) (xs : Tape) (b : Bool) :
    step (finish m x y xs b) = none := rfl

theorem retime {n k : Nat} {s u : State} (h : Run step s n u) (e : n = k) :
    Run step s k u := e ▸ h

theorem Span.retime {K n k : Nat} {s u : State} (h : Span step cells K s n u) (e : n = k) :
    Span step cells K s k u := e ▸ h

theorem start_cells (m : Nat) (x y : BitVec p) (xs : Tape) :
    cells (start m x y xs) = m + 2*xs.length + 4*p + 7 := by
  simp only [cells,start,Probe.cells,Probe.start,Dict.length_entry,List.length_nil]
  omega

theorem ready_cells (m : Nat) (x y : BitVec p) (xs : Tape) :
    cells ⟨.ask,[],[],Probe.start m (Probe.key x y) xs⟩ = m + 2*xs.length + 2*p + 7 := by
  simp only [cells,Probe.cells,Probe.start,Probe.length_key,List.length_nil]
  omega

theorem finish_cells (m : Nat) (x y : BitVec p) (xs : Tape) (b : Bool) :
    cells (finish m x y xs b) = m + 2*xs.length + 4*p + 7 := by
  simp only [cells,finish,Probe.cells,Dict.length_entry,List.length_nil]
  omega

/-- Pop two equally long low-first doubled words in lockstep onto the
query. The high bits end on top, in the column order. Every prefix
fits the start allowance. -/
private theorem form (a b : Word) (m : Nat) (xs q : Tape) (h : a.length = b.length) {K : Nat}
    (le : m + 2*(a.length + b.length + q.length + xs.length) + 7 ≤ K) :
    Span step cells K ⟨.form, a.map Dict.copy, b.map Dict.copy, Probe.start m q xs⟩ (a.length+1)
      ⟨.ask, [], [], Probe.start m (a.reverse.zip b.reverse ++ q) xs⟩ := by
  induction a generalizing b q with
  | nil =>
    have e : b = [] := by
      cases b with
      | nil => rfl
      | cons v b => simp at h
    subst e
    have first : step ⟨.form, [], [], Probe.start m q xs⟩ =
        some ⟨.ask,[],[],Probe.start m ([].reverse.zip [].reverse ++ q) xs⟩ := rfl
    have zz : ([].reverse.zip ([] : Word).reverse ++ q).length = q.length := rfl
    have c0 : cells ⟨.form, ([] : Word).map Dict.copy, ([] : Word).map Dict.copy,
        Probe.start m q xs⟩ = m + 2*(q.length + xs.length) + 7 := by
      simp only [cells,Probe.cells,Probe.start,List.length_map,List.length_nil]
      omega
    have c1 : cells ⟨.ask,[],[],Probe.start m ([].reverse.zip ([] : Word).reverse ++ q) xs⟩ =
        m + 2*(q.length + xs.length) + 7 := by
      simp only [cells,Probe.cells,Probe.start,List.length_nil,zz]
      omega
    rw [List.length_nil] at le
    simp only [Nat.zero_add] at le
    exact .next (by rw [c0]; exact le) first (.stop (by rw [c1]; exact le))
  | cons u a ih =>
    cases b with
    | nil => simp at h
    | cons v b =>
      have h' : a.length = b.length := by simpa using h
      have first : step ⟨.form, (u :: a).map Dict.copy, (v :: b).map Dict.copy, Probe.start m q xs⟩ =
          some ⟨.form, a.map Dict.copy, b.map Dict.copy, Probe.start m ((u,v) :: q) xs⟩ := rfl
      have c0 : cells ⟨.form, (u :: a).map Dict.copy, (v :: b).map Dict.copy, Probe.start m q xs⟩ =
          m + 2*((u :: a).length + (v :: b).length + q.length + xs.length) + 7 := by
        simp only [cells,Probe.cells,Probe.start,List.length_map,List.length_cons,List.length_nil]
        omega
      rw [List.length_cons, List.reverse_cons, List.reverse_cons,
        List.zip_append (by simp [List.length_reverse,h']),
        show [u].zip [v] = [(u,v)] from rfl, List.append_assoc, List.singleton_append]
      have le' : m + 2*(a.length + b.length + ((u,v) :: q).length + xs.length) + 7 ≤ K := by
        simp only [List.length_cons] at le ⊢
        omega
      exact .next (by rw [c0]; exact le) first (ih b ((u,v) :: q) h' le')

/-- The probe runs inside the ask mode. Its own allowance covers
the two mode bits. -/
private theorem ask (es : List (Row p w)) (x y : BitVec p) {K : Nat}
    (le : Probe.space es.length p + 2 ≤ K) :
    Span step cells K (⟨.ask,[],[],Probe.start es.length (Probe.key x y) (Probe.tape (columns es))⟩)
      (Probe.time es.length p)
      (⟨.ask,[],[],Probe.finish es.length (Probe.key x y) (Probe.tape (columns es))
        (Build.graph names es x.toNat y.toNat)⟩) :=
  (Probe.directed es x y).lift (g := step) (space := cells) (limit := K)
    (fun u => ⟨.ask,[],[],u⟩) (by
      intro u hu
      simp only [cells,List.length_nil]
      omega) (by
      intro u v e
      simp only [step]
      rw [e])

/-- Pop the query in lockstep back onto both registers. The register
bits return, so the halt is the peak of this pass. -/
private theorem restore (q : Tape) (m : Nat) (xs : Tape) (c : Bool) (l r : Tape) {K : Nat}
    (le : m + 2*(q.length + l.length + (q.length + r.length) + xs.length) + 7 ≤ K) :
    Span step cells K ⟨.restore, l, r, ⟨.done,m,0,q,[],xs,[],true,c⟩⟩ (q.length+1)
      ⟨.done, (q.map (fun z : Bool × Bool => (z.1,z.1))).reverse ++ l,
        (q.map (fun z : Bool × Bool => (z.2,z.2))).reverse ++ r,
        ⟨.done,m,0,[],[],xs,[],true,c⟩⟩ := by
  induction q generalizing l r with
  | nil =>
    have first : step ⟨.restore, l, r, ⟨.done,m,0,[],[],xs,[],true,c⟩⟩ =
        some ⟨.done,l,r,⟨.done,m,0,[],[],xs,[],true,c⟩⟩ := rfl
    have c0 : cells ⟨.restore, l, r, ⟨.done,m,0,[],[],xs,[],true,c⟩⟩ =
        m + 2*(l.length + r.length + xs.length) + 7 := by
      simp only [cells,Probe.cells,List.length_nil]
      omega
    have c1 : cells ⟨.done, l, r, ⟨.done,m,0,[],[],xs,[],true,c⟩⟩ =
        m + 2*(l.length + r.length + xs.length) + 7 := by
      simp only [cells,Probe.cells,List.length_nil]
      omega
    have zz : (([] : Tape).map (fun z : Bool × Bool => (z.1,z.1))).reverse ++ l = l := rfl
    have zz2 : (([] : Tape).map (fun z : Bool × Bool => (z.2,z.2))).reverse ++ r = r := rfl
    rw [List.length_nil] at le
    simp only [Nat.zero_add] at le
    rw [zz, zz2]
    exact .next (by rw [c0]; omega) first (.stop (by rw [c1]; omega))
  | cons ab q ih =>
    obtain ⟨a,b⟩ := ab
    have first : step ⟨.restore, l, r, ⟨.done,m,0,(a,b) :: q,[],xs,[],true,c⟩⟩ =
        some ⟨.restore, (a,a) :: l, (b,b) :: r, ⟨.done,m,0,q,[],xs,[],true,c⟩⟩ := rfl
    have c0 : cells ⟨.restore, l, r, ⟨.done,m,0,(a,b) :: q,[],xs,[],true,c⟩⟩ =
        m + 2*(((a,b) :: q).length + xs.length) + 2*(l.length + r.length) + 7 := by
      simp only [cells,Probe.cells,List.length_cons,List.length_nil]
      omega
    have le' : m + 2*(q.length + ((a,a) :: l).length + (q.length + ((b,b) :: r).length) + xs.length) + 7 ≤ K := by
      simp only [List.length_cons] at le ⊢
      omega
    have end_eq : (((a,b) :: q).map (fun z : Bool × Bool => (z.1,z.1))).reverse ++ l =
        (q.map (fun z : Bool × Bool => (z.1,z.1))).reverse ++ (a,a) :: l := by
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    have end_eq2 : (((a,b) :: q).map (fun z : Bool × Bool => (z.2,z.2))).reverse ++ r =
        (q.map (fun z : Bool × Bool => (z.2,z.2))).reverse ++ (b,b) :: r := by
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [List.length_cons, end_eq, end_eq2]
    exact .next (by rw [c0]; omega) first (ih ((a,a) :: l) ((b,b) :: r) le')

private theorem left_back (x y : BitVec p) :
    (Probe.key x y).map (fun z => (z.1,z.1)) = (Dict.entry x).reverse := by
  have h : (word x).reverse.length ≤ (word y).reverse.length := by simp [length_word]
  show (((word x).reverse.zip (word y).reverse).map fun z => (z.1,z.1)) = _
  rw [show (fun z : Bool × Bool => (z.1,z.1)) = Dict.copy ∘ Prod.fst from rfl, ← List.map_map,
    List.map_fst_zip h, List.map_reverse]
  rfl

private theorem right_back (x y : BitVec p) :
    (Probe.key x y).map (fun z => (z.2,z.2)) = (Dict.entry y).reverse := by
  have h : (word y).reverse.length ≤ (word x).reverse.length := by simp [length_word]
  show (((word x).reverse.zip (word y).reverse).map fun z => (z.2,z.2)) = _
  rw [show (fun z : Bool × Bool => (z.2,z.2)) = Dict.copy ∘ Prod.snd from rfl, ← List.map_map,
    List.map_snd_zip h, List.map_reverse]
  rfl

theorem tape_length (es : List (Row p w)) : (Probe.tape (columns es)).length = es.length * p := by
  have all (rs : List (Row p w)) : (rs.map Probe.pair).flatten.length = rs.length * p := by
    induction rs with
    | nil => simp
    | cons e rs ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, Probe.pair, Probe.length_key, ih,
        List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [(Probe.layout es).2, all, List.length_reverse]

/-- The charged call from two dictionary names: formation, probe and
restoration. The answer is the directed occurrence predicate. -/
theorem directed (es : List (Row p w)) (x y : BitVec p) :
    Span step cells (space es.length p) (start es.length x y (Probe.tape (columns es)))
      (time es.length p)
      (finish es.length x y (Probe.tape (columns es))
        (Build.graph names es x.toNat y.toNat)) := by
  have hl : (Probe.key x y).length = p := Probe.length_key x y
  have ht : (Probe.tape (columns es)).length = es.length * p := tape_length es
  have f := form (word x) (word y) es.length (Probe.tape (columns es)) []
    (by simp [length_word]) (K := space es.length p) (by
      simp only [length_word, ht, space, Probe.space, List.length_nil]
      omega)
  rw [show (word x).map Dict.copy = Dict.entry x from rfl,
    show (word y).map Dict.copy = Dict.entry y from rfl,
    show (word x).reverse.zip (word y).reverse ++ ([] : Tape) = Probe.key x y by
      rw [Probe.key, List.append_nil],
    show (word x).length + 1 = p + 1 by rw [length_word]] at f
  have a := ask es x y (K := space es.length p) (by unfold space; omega)
  rw [show Probe.finish es.length (Probe.key x y) (Probe.tape (columns es))
      (Build.graph names es x.toNat y.toNat) =
      ⟨.done,es.length,0,Probe.key x y,[],Probe.tape (columns es),[],true,
        Build.graph names es x.toNat y.toNat⟩ from rfl] at a
  have s := restore (Probe.key x y) es.length (Probe.tape (columns es))
    (Build.graph names es x.toNat y.toNat) [] [] (K := space es.length p) (by
      simp only [hl, ht, space, Probe.space, List.length_nil]
      omega)
  rw [show (Probe.key x y).length + 1 = p + 1 by rw [hl]] at s
  rw [left_back, right_back, List.reverse_reverse, List.reverse_reverse, List.append_nil,
    List.append_nil] at s
  have sw : step ⟨.ask,[],[],⟨.done,es.length,0,Probe.key x y,[],Probe.tape (columns es),[],true,
      Build.graph names es x.toNat y.toNat⟩⟩ =
      some ⟨.restore,[],[],⟨.done,es.length,0,Probe.key x y,[],Probe.tape (columns es),[],true,
        Build.graph names es x.toNat y.toNat⟩⟩ := rfl
  have ab := a.bound a.run (Nat.le_refl _)
  rw [start]
  exact Span.retime (f.append (a.append (.next ab sw s))) (by unfold time; omega)

/-- The exact run. -/
theorem call (es : List (Row p w)) (x y : BitVec p) :
    Run step (start es.length x y (Probe.tape (columns es))) (time es.length p)
      (finish es.length x y (Probe.tape (columns es)) (Build.graph names es x.toNat y.toNat)) :=
  (directed es x y).run

def eval : Nat → State → State
  | 0, s => s
  | k+1, s => eval k ((step s).getD s)

theorem eval_exact {s t : State} {n : Nat} (r : Run step s n t) : eval n s = t := by
  induction r with
  | nil => rfl
  | next e _ ih => rw [eval,e]; exact ih

/-- The physical call answers exactly the adapter that the checked
search uses on natural names. -/
theorem adj_eq (es : List (Row p w)) (x y : BitVec p) :
    (eval (time es.length p) (start es.length x y (Probe.tape (columns es)))).probe.seen =
      Probe.adj p es.length (columns es) x.toNat y.toNat := by
  rw [eval_exact (call es x y)]
  unfold Probe.adj
  have h : x.toNat < 2^p ∧ y.toNat < 2^p := ⟨x.isLt, y.isLt⟩
  rw [dite_eq_left h]
  dsimp only
  rw [BitVec.ofNatLT_toNat, BitVec.ofNatLT_toNat, Probe.eval_exact (Probe.directed es x y).run]
  rfl

end URMBitRun.Graph.Query

#print axioms URMBitRun.Graph.Query.step
#print axioms URMBitRun.Graph.Query.halt
#print axioms URMBitRun.Graph.Query.start_cells
#print axioms URMBitRun.Graph.Query.ready_cells
#print axioms URMBitRun.Graph.Query.finish_cells
#print axioms URMBitRun.Graph.Query.tape_length
#print axioms URMBitRun.Graph.Query.directed
#print axioms URMBitRun.Graph.Query.call
#print axioms URMBitRun.Graph.Query.adj_eq
