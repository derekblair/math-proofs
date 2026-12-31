import URMPostorderGraphSweep

/-!
The search's traversal of the enumerated pairs. `VertexCut.links` keeps
an arc from $x$ to $y$ when either orientation is an edge, so the
separator search reads the directed table only through its symmetric
closure; `Build.search_congr` makes this precise for the whole search,
including the trial count and the returned tree. Two sweeps of the same
two dictionaries give the directed table and its aligned transpose: the
second is the sweep of the packet with the two names of every record
exchanged, which is the same two endpoint columns paired the other way.
The matrix pass pops both answer stacks in lockstep and keeps the
disjunction. The latest answer leaves first, so the output is the
symmetrized table in row-major order, the order in which `links` visits
the pairs, with the first pair on top. Unequal stacks stall. Every step
moves one bit on each of the two inputs and one bit to the output, so
storage decreases by one bit per step and the start is the peak.
-/
set_option autoImplicit false

namespace URMBitRun.Graph.Matrix
open Trial URMSeparator
open Sweep (table answer)

variable {p w : Nat}

inductive Mode where
  | read | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  a : List Bool
  b : List Bool
  out : List Bool
  deriving DecidableEq, Repr

def step (s : State) : Option State :=
  match s with
  | ⟨.read, a::as, b::bs, o⟩ => some ⟨.read, as, bs, (a || b)::o⟩
  | ⟨.read, [], [], o⟩ => some ⟨.done, [], [], o⟩
  | _ => none

/-- Two bits per unread answer pair, one per output bit and one mode bit. -/
def cells (s : State) := s.a.length + s.b.length + s.out.length + 1

def start (a b : List Bool) : State := ⟨.read, a, b, []⟩
def finish (o : List Bool) : State := ⟨.done, [], [], o⟩

/-- Componentwise disjunction of two lists. -/
def join (u v : List Bool) : List Bool := (u.zip v).map fun z => z.1 || z.2

theorem halt (o : List Bool) : step (finish o) = none := rfl

theorem Span.retime {K n k : Nat} {s u : State} (h : Span step cells K s n u) (e : n = k) :
    Span step cells K s k u := e ▸ h

/-- Pop both stacks in lockstep. The output holds the disjunctions in
pop order, latest on top, above the earlier output. -/
private theorem readAux (u : List Bool) : ∀ (v : List Bool), u.length = v.length →
    ∀ (o : List Bool) {K : Nat}, cells ⟨.read, u, v, o⟩ ≤ K →
    Span step cells K ⟨.read, u, v, o⟩ (u.length+1) ⟨.done, [], [], (join u v).reverse ++ o⟩ := by
  induction u with
  | nil =>
    intro v h o K le
    have e : v = [] := by
      cases v with
      | nil => rfl
      | cons b v => simp at h
    subst e
    have first : step ⟨.read, [], [], o⟩ = some ⟨.done, [], [], o⟩ := rfl
    have last : cells ⟨.done, [], [], o⟩ ≤ K := by
      have := le
      simp only [cells, List.length_nil] at this ⊢
      omega
    simp only [join, List.zip_nil_left, List.map_nil, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.zero_add]
    exact .next le first (.stop last)
  | cons a u ih =>
    intro v h o K le
    cases v with
    | nil => simp at h
    | cons b v =>
      have h' : u.length = v.length := by simpa using h
      have first : step ⟨.read, a::u, b::v, o⟩ = some ⟨.read, u, v, (a || b)::o⟩ := rfl
      have next : cells ⟨.read, u, v, (a || b)::o⟩ ≤ K := by
        have := le
        simp only [cells, List.length_cons] at this ⊢
        omega
      have rest := ih v h' ((a || b)::o) next
      have end_eq : (join (a::u) (b::v)).reverse ++ o = (join u v).reverse ++ (a || b)::o := by
        simp only [join, List.zip_cons_cons, List.map_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append]
      rw [end_eq, List.length_cons]
      exact .next le first (Span.retime rest (by omega))

/-- The exact run on two equally long stacks; the start is the peak. -/
theorem run (u v : List Bool) (h : u.length = v.length) :
    Span step cells (2*u.length+1) (start u v) (u.length+1) (finish ((join u v).reverse)) := by
  have le : cells (start u v) ≤ 2*u.length+1 := by
    simp only [cells, start, h, List.length_nil]
    omega
  simpa only [start, finish, List.append_nil] using readAux u v h [] le

theorem call (u v : List Bool) (h : u.length = v.length) :
    Run step (start u v) (u.length+1) (finish ((join u v).reverse)) :=
  (run u v h).run

/-- A stack shorter than its partner stalls the read. -/
theorem stall (a b : Bool) (as bs : List Bool) (o : List Bool) :
    step ⟨.read, a::as, [], o⟩ = none ∧ step ⟨.read, [], b::bs, o⟩ = none := ⟨rfl, rfl⟩

/-- Zipping commutes with reversal on equally long lists. -/
private theorem zip_reverse : ∀ (u v : List Bool), u.length = v.length →
    (u.zip v).reverse = u.reverse.zip v.reverse := by
  intro u
  induction u with
  | nil =>
    intro v h
    have e : v = [] := by
      cases v with
      | nil => rfl
      | cons b v => simp at h
    subst e
    rfl
  | cons a u ih =>
    intro v h
    cases v with
    | nil => simp at h
    | cons b v =>
      have h' : u.length = v.length := by simpa using h
      have split : (u.reverse ++ [a]).zip (v.reverse ++ [b]) = u.reverse.zip v.reverse ++ [(a, b)] :=
        List.zip_append (by simp only [List.length_reverse]; exact h')
      rw [List.zip_cons_cons, List.reverse_cons, List.reverse_cons, List.reverse_cons, split, ← ih v h']

theorem join_reverse (u v : List Bool) (h : u.length = v.length) :
    join u.reverse v.reverse = (join u v).reverse := by
  unfold join
  rw [← List.map_reverse, zip_reverse u v h]

theorem join_length (u v : List Bool) (h : u.length = v.length) :
    (join u v).length = u.length := by
  unfold join
  rw [List.length_map, List.length_zip, Nat.min_eq_left (Nat.le_of_eq h)]

private theorem zip_getElem : ∀ (u v : List Bool) (i : Nat) (h1 : i < u.length) (h2 : i < v.length),
    (u.zip v)[i]'(by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨h1, h2⟩) = (u[i], v[i])
  | [], _, i, h1, _ => by simp at h1
  | a::u, [], i, _, h2 => by simp at h2
  | a::u, b::v, 0, _, _ => rfl
  | a::u, b::v, i+1, h1, h2 => by
    have e1 := h1
    have e2 := h2
    simp only [List.length_cons, Nat.lt_succ_iff] at e1 e2
    simp only [List.zip_cons_cons, List.getElem_cons_succ]
    exact zip_getElem u v i e1 e2

theorem join_getElem (u v : List Bool) (h : u.length = v.length) (i : Nat) (hi : i < u.length) :
    (join u v)[i]'(by rw [join_length u v h]; exact hi) = (u[i] || v[i]'(h ▸ hi)) := by
  unfold join
  have hm : i < (u.zip v).length := by
    rw [List.length_zip, Nat.min_eq_left (Nat.le_of_eq h)]
    exact hi
  rw [List.getElem_map, zip_getElem u v i hi (h ▸ hi)]

/-! ### The exchanged packet -/

/-- The packet with the two names of every record exchanged. -/
def swap (e : Row p w) : Row p w := ((e.1.2, e.1.1), e.2.1, e.2.2.1, e.2.2.2)

theorem swap_iff (e : Row p w) (x y : Nat) :
    names (swap e) = (x,y) ↔ names e = (y,x) := by
  simp [swap, names, Prod.mk.injEq, and_comm]

/-- The exchanged packet answers the transposed question. -/
theorem answer_swap (es : List (Row p w)) (x y : BitVec p) :
    answer (es.map swap) x y = answer es y x := by
  unfold answer Build.graph
  rw [List.any_map]
  simp only [Function.comp_def]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨e, m, eq⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨e, m, decide_eq_true ((swap_iff e _ _).mp (of_decide_eq_true eq))⟩
  · intro h
    obtain ⟨e, m, eq⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨e, m, decide_eq_true ((swap_iff e _ _).mpr (of_decide_eq_true eq))⟩

theorem table_length (es : List (Row p w)) (xs ys : List (BitVec p)) :
    (table es xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [table]
  | cons x xs ih =>
    rw [Sweep.table_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
    omega

/-- The symmetrized table in row-major order: the left name advances
slowest and the first pair is on top. -/
def sym (es : List (Row p w)) (xs ys : List (BitVec p)) : List Bool :=
  join (table es xs ys) (table (es.map swap) xs ys)

/-- One pop per ordered pair and the exit. -/
def time (d d' : Nat) := d*d' + 1

/-- Both answer stacks, one bit per pair and one mode bit. -/
def space (d d' : Nat) := 2*(d*d') + 1

/-- The matrix pass on the two sweep outputs: exactly the symmetrized
table at the halt, which is the peak. -/
theorem pass (es : List (Row p w)) (xs ys : List (BitVec p)) :
    Span step cells (space xs.length ys.length)
      (start (table es xs ys).reverse (table (es.map swap) xs ys).reverse)
      (time xs.length ys.length)
      (finish (sym es xs ys)) := by
  have hl : (table es xs ys).reverse.length = (table (es.map swap) xs ys).reverse.length := by
    simp only [List.length_reverse, table_length]
  have hr : (join (table es xs ys).reverse (table (es.map swap) xs ys).reverse).reverse =
      sym es xs ys := by
    rw [join_reverse _ _ (by rw [table_length, table_length]), List.reverse_reverse]
    rfl
  have h := run _ _ hl
  rw [List.length_reverse, table_length] at h
  rw [hr] at h
  exact Span.retime h rfl

theorem call_pass (es : List (Row p w)) (xs ys : List (BitVec p)) :
    Run step (start (table es xs ys).reverse (table (es.map swap) xs ys).reverse)
      (time xs.length ys.length) (finish (sym es xs ys)) :=
  (pass es xs ys).run

def eval : Nat → State → State
  | 0, s => s
  | k+1, s => eval k ((step s).getD s)

theorem eval_exact {s t : State} {n : Nat} (r : Run step s n t) : eval n s = t := by
  induction r with
  | nil => rfl
  | next e _ ih => rw [eval,e]; exact ih

/-- The output stack is the symmetrized table, first pair on top. -/
theorem sym_eq (es : List (Row p w)) (xs ys : List (BitVec p)) :
    (eval (time xs.length ys.length)
      (start (table es xs ys).reverse (table (es.map swap) xs ys).reverse)).out = sym es xs ys := by
  rw [eval_exact (call_pass es xs ys)]
  rfl

/-- Exchanging the two names of every record exchanges the two endpoint
columns and keeps the masks and scores. -/
theorem columns_swap (es : List (Row p w)) :
    columns (es.map swap) = ⟨(columns es).y, (columns es).x,
      (columns es).required, (columns es).allowed, (columns es).score⟩ := by
  have all (rs : List (Row p w)) : (rs.map swap).foldr push {} =
      ⟨(rs.foldr push {}).y, (rs.foldr push {}).x,
       (rs.foldr push {}).required, (rs.foldr push {}).allowed,
       (rs.foldr push {}).score⟩ := by
    induction rs with
    | nil => rfl
    | cons e rs ih =>
      rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih]
      simp only [push, swap]
  rw [columns, columns, ← List.map_reverse]
  exact all es.reverse

private theorem zip_swap : ∀ (u v : List Bool), v.zip u = (u.zip v).map Prod.swap
  | [], [] => rfl
  | [], b::v => rfl
  | a::u, [] => rfl
  | a::u, b::v => by
    rw [List.zip_cons_cons, List.zip_cons_cons, List.map_cons]
    exact congrArg (fun t => (b,a) :: t) (zip_swap u v)

/-- The pair probe of the exchanged packet is the same two columns with
each cell exchanged: a pairing of the tops, not a copy. -/
theorem tape_swap (es : List (Row p w)) :
    Probe.tape (columns (es.map swap)) = (Probe.tape (columns es)).map Prod.swap := by
  simp only [Probe.tape, columns_swap]
  exact zip_swap (columns es).x (columns es).y

/-- The second sweep is the ordinary sweep on the same two dictionaries,
the two endpoint columns being paired the other way. Its probe tape is
the same length and the sweep restores it. -/
theorem sweep_transpose (es : List (Row p w)) (xs ys : List (BitVec p)) :
    Span Sweep.step Sweep.cells (Sweep.space es.length p xs.length ys.length)
      (Sweep.start es.length xs ys ((Probe.tape (columns es)).map Prod.swap))
      (Sweep.time xs.length ys.length p es.length)
      (Sweep.finish es.length xs ys ((Probe.tape (columns es)).map Prod.swap)
        (table (es.map swap) xs ys).reverse) := by
  have h := Sweep.sweep (es.map swap) xs ys
  rw [List.length_map, tape_swap es] at h
  exact h

/-! ### Entries and the arcs of the search -/

/-- The bound of an entry of a row-major table. -/
theorem entry_bound {i j d d' : Nat} (hi : i < d) (hj : j < d') : i*d' + j < d*d' := by
  have h := Nat.mul_le_mul_right d' (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

theorem table_getElem (es : List (Row p w)) (xs ys : List (BitVec p)) : ∀ (i j : Nat)
    (hi : i < xs.length) (hj : j < ys.length),
    (table es xs ys)[i*ys.length+j]'(by rw [table_length]; exact entry_bound hi hj) =
    answer es xs[i] ys[j] := by
  induction xs with
  | nil =>
    intro i j hi
    simp at hi
  | cons x xs ih =>
    intro i j hi hj
    cases i with
    | zero =>
      have hlen : (ys.map (answer es x)).length = ys.length := List.length_map _
      have hidx : j < (ys.map (answer es x)).length := by
        rw [List.length_map]
        exact hj
      simp only [Sweep.table_cons, Nat.zero_mul, Nat.zero_add, List.getElem_append_left hidx,
        List.getElem_map, List.getElem_cons_zero]
    | succ i =>
      have e : i < xs.length := by simpa using hi
      have hlen : (ys.map (answer es x)).length = ys.length := List.length_map _
      have hlt : (ys.map (answer es x)).length ≤ i*ys.length + ys.length + j := by
        rw [hlen]
        omega
      have hlen2 : i*ys.length + ys.length + j <
          (ys.map (answer es x) ++ table es xs ys).length := by
        rw [List.length_append, hlen, table_length]
        have := entry_bound e hj
        omega
      simp only [Nat.succ_mul, Sweep.table_cons, List.getElem_append_right hlt, List.length_map,
        List.getElem_cons_succ]
      have idx : i*ys.length + ys.length + j - ys.length = i*ys.length + j := by omega
      simp only [idx]
      exact ih i j e hj

theorem sym_length (es : List (Row p w)) (xs ys : List (BitVec p)) :
    (sym es xs ys).length = xs.length * ys.length := by
  unfold sym
  rw [join_length _ _ (by rw [table_length, table_length]), table_length]

/-- Each entry of the symmetrized table is the symmetric closure that
`links` keeps, with the left name from the row and the right name from
the column. -/
theorem sym_getElem (es : List (Row p w)) (xs ys : List (BitVec p)) (i j : Nat)
    (hi : i < xs.length) (hj : j < ys.length) :
    (sym es xs ys)[i*ys.length+j]'(by rw [sym_length]; exact entry_bound hi hj) =
    (answer es xs[i] ys[j] || answer es ys[j] xs[i]) := by
  have hl : (table es xs ys).length = (table (es.map swap) xs ys).length := by
    rw [table_length, table_length]
  have hlen : i*ys.length + j < (table es xs ys).length := by
    rw [table_length]
    exact entry_bound hi hj
  simp only [sym, join_getElem _ _ hl _ hlen, table_getElem es xs ys i j hi hj,
    table_getElem (es.map swap) xs ys i j hi hj, answer_swap]

theorem links_mem (adj : Nat → Nat → Bool) (U : List Nat) (a b : Nat) :
    (VertexCut.Node.output a, VertexCut.Node.input b) ∈ VertexCut.links adj U ↔
      a ∈ U ∧ b ∈ U ∧ (adj a b || adj b a) = true := by
  unfold VertexCut.links
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, VertexCut.Node.output.injEq,
    VertexCut.Node.input.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, y, ⟨hy, hs⟩, rfl, rfl⟩
    exact ⟨hx, hy, hs⟩
  · rintro ⟨ha, hb, hs⟩
    exact ⟨a, ha, b, ⟨hb, hs⟩, rfl, rfl⟩

/-- The symmetrized table answers exactly the membership question that
`links` asks of the ordered pairs of the two dictionaries. -/
theorem sym_mem (es : List (Row p w)) (xs ys : List (BitVec p)) (i j : Nat)
    (hi : i < xs.length) (hj : j < ys.length) :
    (sym es xs ys)[i*ys.length+j]'(by rw [sym_length]; exact entry_bound hi hj) = true ↔
      (VertexCut.Node.output (xs[i]'hi).toNat, VertexCut.Node.input (ys[j]'hj).toNat) ∈
        VertexCut.links (Build.graph names es) ((xs ++ ys).map BitVec.toNat) := by
  rw [sym_getElem es xs ys i j hi hj, links_mem]
  have mx : (xs[i]'hi).toNat ∈ (xs ++ ys).map BitVec.toNat := by
    exact List.mem_map.mpr ⟨xs[i], List.mem_append_left _ (List.getElem_mem hi), rfl⟩
  have my : (ys[j]'hj).toNat ∈ (xs ++ ys).map BitVec.toNat := by
    exact List.mem_map.mpr ⟨ys[j], List.mem_append_right _ (List.getElem_mem hj), rfl⟩
  simp only [answer, mx, my, true_and]

end URMBitRun.Graph.Matrix

/-! ### The search depends on the symmetric closure only -/

namespace URMSeparator.VertexCut

theorem links_congr {adj adj' : Nat → Nat → Bool}
    (h : ∀ x y, (adj x y || adj y x) = (adj' x y || adj' y x)) (U : List Nat) :
    links adj U = links adj' U := by
  unfold links
  have flat {l : List Nat} {f g : Nat → List (Node × Node)} (e : ∀ x ∈ l, f x = g x) :
      l.flatMap f = l.flatMap g := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, e x List.mem_cons_self,
        ih (fun z m => e z (List.mem_cons_of_mem _ m))]
  apply flat
  intro x _
  rw [List.filter_congr (p := fun y => adj x y || adj y x)
    (q := fun y => adj' x y || adj' y x) (fun y _ => h x y)]

theorem network_congr {adj adj' : Nat → Nat → Bool}
    (h : ∀ x y, (adj x y || adj y x) = (adj' x y || adj' y x)) (U A C : List Nat) (r : Nat) :
    network adj U A C r = network adj' U A C r := by
  unfold network protectedArcs
  rw [links_congr h]

theorem search_congr {adj adj' : Nat → Nat → Bool}
    (h : ∀ x y, (adj x y || adj y x) = (adj' x y || adj' y x)) (U A C : List Nat) (r : Nat) :
    search adj U A C r = search adj' U A C r := by
  unfold search
  rw [network_congr h]

end URMSeparator.VertexCut

namespace URMSeparator.TerminalSearch

theorem trial_congr {adj adj' : Nat → Nat → Bool}
    (h : ∀ x y, (adj x y || adj y x) = (adj' x y || adj' y x)) (U W : List Nat) (k : Nat)
    (m : Mark) : trial adj U W k m = trial adj' U W k m := by
  unfold trial
  dsimp only
  rw [VertexCut.search_congr h]

theorem run_congr {adj adj' : Nat → Nat → Bool}
    (h : ∀ x y, (adj x y || adj y x) = (adj' x y || adj' y x)) (U W : List Nat) (k : Nat) :
    run adj U W k = run adj' U W k := by
  unfold run
  rw [funext (trial_congr h U W k)]

end URMSeparator.TerminalSearch

namespace URMSeparator.Build

theorem grow_congr {adj adj' : Nat → Nat → Bool}
    (h : ∀ x y, (adj x y || adj y x) = (adj' x y || adj' y x)) (k : Nat) :
    ∀ (fuel : Nat) (X I : List Nat), grow adj k fuel X I = grow adj' k fuel X I := by
  intro fuel
  induction fuel with
  | zero => intro X I; rfl
  | succ fuel ih =>
    intro X I
    rw [grow, grow]
    dsimp only
    rw [TerminalSearch.run_congr h]
    split
    · rfl
    · split
      · rfl
      · rw [ih, ih]

theorem scan_congr {adj adj' : Nat → Nat → Bool}
    (h : ∀ x y, (adj x y || adj y x) = (adj' x y || adj' y x)) (U : List Nat) :
    ∀ (n k : Nat), scan adj U n k = scan adj' U n k := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    rw [scan, scan]
    dsimp only
    rw [grow_congr h k]
    split
    · rfl
    · rw [ih]

/-- The search reads the adjacency only through its symmetric closure:
the trial count, the guess and the whole tree are the same. -/
theorem search_congr {adj adj' : Nat → Nat → Bool}
    (h : ∀ x y, (adj x y || adj y x) = (adj' x y || adj' y x)) (U : List Nat) :
    search adj U = search adj' U :=
  scan_congr h U U.length 1

theorem search_symmetric (adj : Nat → Nat → Bool) (U : List Nat) :
    search (fun x y => adj x y || adj y x) U = search adj U :=
  search_congr (fun x y => by simp only [Bool.or_comm (adj y x) (adj x y), Bool.or_self]) U

end URMSeparator.Build

#print axioms URMBitRun.Graph.Matrix.step
#print axioms URMBitRun.Graph.Matrix.cells
#print axioms URMBitRun.Graph.Matrix.halt
#print axioms URMBitRun.Graph.Matrix.run
#print axioms URMBitRun.Graph.Matrix.call
#print axioms URMBitRun.Graph.Matrix.stall
#print axioms URMBitRun.Graph.Matrix.join_reverse
#print axioms URMBitRun.Graph.Matrix.join_length
#print axioms URMBitRun.Graph.Matrix.join_getElem
#print axioms URMBitRun.Graph.Matrix.swap_iff
#print axioms URMBitRun.Graph.Matrix.answer_swap
#print axioms URMBitRun.Graph.Matrix.table_length
#print axioms URMBitRun.Graph.Matrix.pass
#print axioms URMBitRun.Graph.Matrix.call_pass
#print axioms URMBitRun.Graph.Matrix.eval_exact
#print axioms URMBitRun.Graph.Matrix.sym_eq
#print axioms URMBitRun.Graph.Matrix.columns_swap
#print axioms URMBitRun.Graph.Matrix.tape_swap
#print axioms URMBitRun.Graph.Matrix.sweep_transpose
#print axioms URMBitRun.Graph.Matrix.table_getElem
#print axioms URMBitRun.Graph.Matrix.sym_getElem
#print axioms URMBitRun.Graph.Matrix.links_mem
#print axioms URMBitRun.Graph.Matrix.sym_mem
#print axioms URMSeparator.VertexCut.links_congr
#print axioms URMSeparator.VertexCut.network_congr
#print axioms URMSeparator.VertexCut.search_congr
#print axioms URMSeparator.TerminalSearch.trial_congr
#print axioms URMSeparator.TerminalSearch.run_congr
#print axioms URMSeparator.Build.grow_congr
#print axioms URMSeparator.Build.scan_congr
#print axioms URMSeparator.Build.search_congr
#print axioms URMSeparator.Build.search_symmetric
