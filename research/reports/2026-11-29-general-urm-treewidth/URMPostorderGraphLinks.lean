import URMPostorderGraphMatrix

/-!
The arc list of the vertex cut on the symmetrized table.
`VertexCut.links` keeps an arc from the output of $x$ to the input of
$y$ when either orientation of the pair is an edge, visiting the
ordered pairs of the vertex list in row-major order. The links pass
reads the symmetrized table, first pair on top, together with the two
dictionaries it was produced from, and pushes the arc of every set
entry. The arcs therefore leave in the order of the table with the
latest on top. A consumer must reverse the arc order while preserving
the cell order inside each arc.

The enumeration is the sweep's. The left dictionary is consumed once,
each name being loaded into the left register and parked; for every
left name the right dictionary is consumed onto a parked tape, each
name being taken into the right register, read and parked, and the
right names are returned before the next row; finally the left
dictionary is recalled. The clock of $p$ marks is never consumed and
the name counts are unary marks carried by the name in flight. For a
set entry both registers are copied through the turn stack onto the
output, each under the two tag cells of its node, and restored: the
output node above the input node, the tag cells above the doubled
name with its low bit on top. Every arc is two node words of $p+2$
cells. The table is consumed; both dictionaries return to their start.
-/
set_option autoImplicit false

namespace URMBitRun.Graph.Links
open Trial URMSeparator VertexCut
open Sweep (answer)
open Matrix (sym)
variable {p w : Nat}

abbrev Tape := Probe.Tape

/-! ### Node words and arcs -/

/-- The natural name of a node; the source and the sink have none. -/
def num : Node → Nat
  | .input v => v
  | .output v => v
  | _ => 0

/-- Two tag cells in front of the name cells of a node. -/
def tag : Node → Tape
  | .source => [(false,false),(false,false)]
  | .sink => [(false,false),(true,true)]
  | .input _ => [(true,true),(false,false)]
  | .output _ => [(true,true),(true,true)]

/-- The doubled name of a node, low bit on top, as the dictionary stores it. -/
def name (p : Nat) (v : Node) : Tape := Dict.entry (BitVec.ofNat p (num v))

/-- A node word: the tag cells on top of the name cells. -/
def node (p : Nat) (v : Node) : Tape := tag v ++ name p v

/-- The arc of one set entry: the output node above the input node. -/
def arc (p : Nat) (x y : BitVec p) : Tape :=
  node p (Node.output x.toNat) ++ node p (Node.input y.toNat)

theorem length_tag (v : Node) : (tag v).length = 2 := by cases v <;> rfl

theorem length_name (p : Nat) (v : Node) : (name p v).length = p := by
  rw [name]
  exact Dict.length_entry _

theorem length_node (p : Nat) (v : Node) : (node p v).length = p + 2 := by
  simp [node, length_tag, length_name]
  omega

theorem ofNat_eq (p : Nat) (x : BitVec p) : BitVec.ofNat p x.toNat = x := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem name_output (p : Nat) (x : BitVec p) : name p (Node.output x.toNat) = Dict.entry x := by
  simp only [name, num, ofNat_eq]

theorem name_input (p : Nat) (x : BitVec p) : name p (Node.input x.toNat) = Dict.entry x := by
  simp only [name, num, ofNat_eq]

theorem length_arc (p : Nat) (x y : BitVec p) : (arc p x y).length = 2*(p+2) := by
  simp [arc, length_node]
  omega

/-- The node word determines the node among names below $2^p$. -/
theorem node_injective {p : Nat} {a b : Node} (ha : num a < 2^p) (hb : num b < 2^p)
    (h : node p a = node p b) : a = b := by
  have hl : (tag a).length = (tag b).length := by simp [length_tag]
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  have hn : num a = num b := by
    have e := (Dict.entry_eq _ _).mp h2
    have t := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at t
  cases a <;> cases b <;> simp_all [tag, num]

/-- The arcs that `links` keeps for the ordered pairs of two dictionaries. -/
def arcs (adj : Nat → Nat → Bool) (xs ys : List (BitVec p)) : List (Node × Node) :=
  xs.flatMap fun x => (ys.filter fun y => adj x.toNat y.toNat || adj y.toNat x.toNat).map fun y =>
    (Node.output x.toNat, Node.input y.toNat)

/-- The arcs from one left name. -/
def outgo (adj : Nat → Nat → Bool) (x : BitVec p) (ys : List (BitVec p)) : List (Node × Node) :=
  (ys.filter fun y => adj x.toNat y.toNat || adj y.toNat x.toNat).map fun y =>
    (Node.output x.toNat, Node.input y.toNat)

/-- The row of the symmetrized table for one left name. -/
def bits (adj : Nat → Nat → Bool) (x : BitVec p) (ys : List (BitVec p)) : List Bool :=
  ys.map fun y => adj x.toNat y.toNat || adj y.toNat x.toNat

/-- The symmetrized table in row-major order, first pair first. -/
def grid (adj : Nat → Nat → Bool) (xs ys : List (BitVec p)) : List Bool :=
  xs.flatMap fun x => bits adj x ys

/-- The arcs as one tape, first arc on top. -/
def flat (p : Nat) (as : List (Node × Node)) : Tape := as.flatMap fun e => node p e.1 ++ node p e.2

theorem arcs_cons (adj : Nat → Nat → Bool) (x : BitVec p) (xs ys : List (BitVec p)) :
    arcs adj (x :: xs) ys = outgo adj x ys ++ arcs adj xs ys := List.flatMap_cons

theorem grid_cons (adj : Nat → Nat → Bool) (x : BitVec p) (xs ys : List (BitVec p)) :
    grid adj (x :: xs) ys = bits adj x ys ++ grid adj xs ys := List.flatMap_cons

theorem flat_cons (p : Nat) (a : Node × Node) (as : List (Node × Node)) :
    flat p (a :: as) = node p a.1 ++ node p a.2 ++ flat p as := List.flatMap_cons

/-- `links` is the arc list of a dictionary paired with itself. -/
theorem arcs_links (adj : Nat → Nat → Bool) (xs : List (BitVec p)) :
    arcs adj xs xs = links adj (xs.map BitVec.toNat) := by
  simp only [arcs, links, List.flatMap_map, List.filter_map, Function.comp_def, List.map_map]

theorem arcs_fit (adj : Nat → Nat → Bool) (xs ys : List (BitVec p)) :
    ∀ e ∈ arcs adj xs ys, num e.1 < 2^p ∧ num e.2 < 2^p := by
  intro e h
  obtain ⟨x, _, hrow⟩ := List.mem_flatMap.mp h
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hrow
  exact ⟨x.isLt, y.isLt⟩

theorem filter_length_count {α : Type} (f : α → Bool) (l : List α) :
    (l.filter f).length = (l.map f).count true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h, ih]

theorem outgo_length (adj : Nat → Nat → Bool) (x : BitVec p) (ys : List (BitVec p)) :
    (outgo adj x ys).length = (bits adj x ys).count true := by
  rw [outgo, bits, List.length_map]
  exact filter_length_count _ _

theorem grid_length (adj : Nat → Nat → Bool) (xs ys : List (BitVec p)) :
    (grid adj xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    rw [grid_cons, List.length_append, bits, List.length_map, ih, List.length_cons, Nat.succ_mul]
    omega

theorem arcs_length (adj : Nat → Nat → Bool) (xs ys : List (BitVec p)) :
    (arcs adj xs ys).length = (grid adj xs ys).count true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [arcs_cons, grid_cons, List.length_append, List.count_append, ih, outgo_length]

theorem flat_length (p : Nat) (as : List (Node × Node)) : (flat p as).length = (2*(p+2)) * as.length := by
  induction as with
  | nil => simp [flat]
  | cons a as ih =>
    have hs : (2*(p+2)) * (as.length + 1) = (2*(p+2)) * as.length + 2*(p+2) := Nat.mul_succ _ _
    rw [flat_cons, List.length_append, List.length_append, length_node, length_node, ih,
      List.length_cons, hs]
    omega

theorem flat_injective {p : Nat} {as bs : List (Node × Node)}
    (ha : ∀ e ∈ as, num e.1 < 2^p ∧ num e.2 < 2^p) (hb : ∀ e ∈ bs, num e.1 < 2^p ∧ num e.2 < 2^p)
    (h : flat p as = flat p bs) : as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have t := congrArg List.length h
      rw [flat_length, flat_length] at t
      simp at t
  | cons a as ih =>
    cases bs with
    | nil =>
      have t := congrArg List.length h
      rw [flat_length, flat_length] at t
      simp at t
    | cons b bs =>
      rw [flat_cons, flat_cons] at h
      obtain ⟨h1, h2⟩ : node p a.1 ++ node p a.2 = node p b.1 ++ node p b.2 ∧ flat p as = flat p bs :=
        List.append_inj h (by simp only [List.length_append, length_node])
      obtain ⟨h3, h4⟩ : node p a.1 = node p b.1 ∧ node p a.2 = node p b.2 :=
        List.append_inj h1 (by simp only [length_node])
      have e1 := node_injective (ha _ List.mem_cons_self).1 (hb _ List.mem_cons_self).1 h3
      have e2 := node_injective (ha _ List.mem_cons_self).2 (hb _ List.mem_cons_self).2 h4
      rw [Prod.ext e1 e2,
        ih (fun e m => ha e (List.mem_cons_of_mem _ m)) (fun e m => hb e (List.mem_cons_of_mem _ m)) h2]

theorem join_append {u₁ u₂ v₁ v₂ : List Bool} (h : u₁.length = v₁.length) :
    Matrix.join (u₁ ++ u₂) (v₁ ++ v₂) = Matrix.join u₁ v₁ ++ Matrix.join u₂ v₂ := by
  unfold Matrix.join
  rw [List.zip_append h, List.map_append]

theorem join_map {α : Type} (f g : α → Bool) (ys : List α) :
    Matrix.join (ys.map f) (ys.map g) = ys.map fun y => f y || g y := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    show Matrix.join (f y :: List.map f ys) (g y :: List.map g ys) = _
    rw [show Matrix.join (f y :: List.map f ys) (g y :: List.map g ys) =
      (f y || g y) :: Matrix.join (List.map f ys) (List.map g ys) from rfl, ih]
    rfl

theorem sym_cons (es : List (Row p w)) (x : BitVec p) (xs ys : List (BitVec p)) :
    sym es (x :: xs) ys = bits (Build.graph names es) x ys ++ sym es xs ys := by
  have hl : (ys.map (answer es x)).length = (ys.map (answer (es.map Matrix.swap) x)).length := by simp
  have sw : ∀ y, answer (es.map Matrix.swap) x y = answer es y x := fun y => Matrix.answer_swap es x y
  unfold sym
  change Matrix.join ((ys.map (answer es x)) ++ Sweep.table es xs ys)
      ((ys.map (answer (es.map Matrix.swap) x)) ++ Sweep.table (es.map Matrix.swap) xs ys) = _
  rw [join_append hl, join_map]
  simp only [sw]
  rfl

theorem sym_table (es : List (Row p w)) (xs ys : List (BitVec p)) :
    sym es xs ys = grid (Build.graph names es) xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sym_cons, grid_cons, ih]

/-! ### The machine -/

inductive Role where
  | load | take | park | drop | return | recall
  deriving DecidableEq, Repr

inductive Side where
  | left | right
  deriving DecidableEq, Repr

inductive Mode where
  | pop (r : Role) | push (r : Role)
  | read
  | cpop (s : Side) | cpush (s : Side) | tag2 (s : Side) | tag1 (s : Side)
  | done
  deriving DecidableEq, Repr

/-- The six name tapes. -/
structure T where
  a : Tape
  b : Tape
  f : Tape
  e : Tape
  l : Tape
  r : Tape
  deriving DecidableEq, Repr

namespace T
/-- The source of a move. -/
def src : Role → T → Tape
  | .load, t => t.a | .take, t => t.b | .park, t => t.r | .drop, t => t.l | .return, t => t.f | .recall, t => t.e

/-- The target of a move. -/
def dst : Role → T → Tape
  | .load, t => t.l | .take, t => t.r | .park, t => t.f | .drop, t => t.e | .return, t => t.b | .recall, t => t.a

/-- The count of names still due from the source of a move. -/
def due : Role → Nat → Nat → Nat → Nat → Nat → Nat
  | .load, na, _, _, _, _ => na
  | .take, _, nb, _, _, _ => nb
  | .park, _, _, _, _, g => g
  | .drop, _, _, _, _, g => g
  | .return, _, _, _, np, _ => np
  | .recall, _, _, ne, _, _ => ne

/-- A register, as the source and target of a copy. -/
def reg : Side → T → Tape
  | .left, t => t.l | .right, t => t.r

def putSrc : Role → T → Tape → T
  | .load, t, v => ⟨v, t.b, t.f, t.e, t.l, t.r⟩
  | .take, t, v => ⟨t.a, v, t.f, t.e, t.l, t.r⟩
  | .park, t, v => ⟨t.a, t.b, t.f, t.e, t.l, v⟩
  | .drop, t, v => ⟨t.a, t.b, t.f, t.e, v, t.r⟩
  | .return, t, v => ⟨t.a, t.b, v, t.e, t.l, t.r⟩
  | .recall, t, v => ⟨t.a, t.b, t.f, v, t.l, t.r⟩

def putDst : Role → T → Tape → T
  | .load, t, v => ⟨t.a, t.b, t.f, t.e, v, t.r⟩
  | .take, t, v => ⟨t.a, t.b, t.f, t.e, t.l, v⟩
  | .park, t, v => ⟨t.a, t.b, v, t.e, t.l, t.r⟩
  | .drop, t, v => ⟨t.a, t.b, t.f, v, t.l, t.r⟩
  | .return, t, v => ⟨t.a, v, t.f, t.e, t.l, t.r⟩
  | .recall, t, v => ⟨v, t.b, t.f, t.e, t.l, t.r⟩

def putReg : Side → T → Tape → T
  | .left, t, v => ⟨t.a, t.b, t.f, t.e, v, t.r⟩
  | .right, t, v => ⟨t.a, t.b, t.f, t.e, t.l, v⟩

def len (t : T) := t.a.length + t.b.length + t.f.length + t.e.length + t.l.length + t.r.length

theorem src_putSrc (r : Role) (t : T) (v : Tape) : src r (putSrc r t v) = v := by cases r <;> rfl
theorem dst_putSrc (r : Role) (t : T) (v : Tape) : dst r (putSrc r t v) = dst r t := by cases r <;> rfl
theorem putSrc_putSrc (r : Role) (t : T) (v u : Tape) : putSrc r (putSrc r t v) u = putSrc r t u := by
  cases r <;> rfl
theorem putSrc_src (r : Role) (t : T) : putSrc r t (src r t) = t := by cases r <;> rfl
theorem len_putSrc (r : Role) (t : T) (v : Tape) :
    (putSrc r t v).len = t.len - (src r t).length + v.length := by
  cases r <;> simp [len, putSrc, src] <;> omega
theorem src_putDst (r : Role) (t : T) (v : Tape) : src r (putDst r t v) = src r t := by cases r <;> rfl
theorem dst_putDst (r : Role) (t : T) (v : Tape) : dst r (putDst r t v) = v := by cases r <;> rfl
theorem putDst_putDst (r : Role) (t : T) (v u : Tape) : putDst r (putDst r t v) u = putDst r t u := by
  cases r <;> rfl
theorem putDst_dst (r : Role) (t : T) : putDst r t (dst r t) = t := by cases r <;> rfl
theorem len_putDst (r : Role) (t : T) (v : Tape) :
    (putDst r t v).len = t.len - (dst r t).length + v.length := by
  cases r <;> simp [len, putDst, dst] <;> omega
theorem reg_putReg (s : Side) (t : T) (v : Tape) : reg s (putReg s t v) = v := by cases s <;> rfl
theorem putReg_putReg (s : Side) (t : T) (v u : Tape) : putReg s (putReg s t v) u = putReg s t u := by
  cases s <;> rfl
theorem putReg_reg (s : Side) (t : T) : putReg s t (reg s t) = t := by cases s <;> rfl
theorem len_putReg (s : Side) (t : T) (v : Tape) :
    (putReg s t v).len = t.len - (reg s t).length + v.length := by
  cases s <;> simp [len, putReg, reg] <;> omega
/-- Popping one symbol: the source loses a cell. -/
theorem len_popSrc (r : Role) (t : T) (x : Bool) (xs : Tape) (h : src r t = (x,x) :: xs) :
    t.len = (putSrc r t xs).len + 1 := by
    have hl := congrArg List.length h
    cases r <;> simp [len, putSrc, src, List.length_cons] at hl ⊢ <;> omega
/-- Pushing one symbol: the target gains a cell. -/
theorem len_pushDst (r : Role) (t : T) (x : Bool) (d : Tape) (h : dst r t = d) :
    (putDst r t ((x,x) :: d)).len = t.len + 1 := by
    have hl := congrArg List.length h
    cases r <;> simp [len, putDst, dst, List.length_cons] at hl ⊢ <;> omega
/-- Popping one symbol of a copy. -/
theorem len_popReg (s : Side) (t : T) (x : Bool) (xs : Tape) (h : reg s t = (x,x) :: xs) :
    t.len = (putReg s t xs).len + 1 := by
    have hl := congrArg List.length h
    cases s <;> simp [len, putReg, reg, List.length_cons] at hl ⊢ <;> omega
/-- Pushing one symbol of a copy. -/
theorem len_pushReg (s : Side) (t : T) (x : Bool) (d : Tape) (h : reg s t = d) :
    (putReg s t ((x,x) :: d)).len = t.len + 1 := by
    have hl := congrArg List.length h
    cases s <;> simp [len, putReg, reg, List.length_cons] at hl ⊢ <;> omega
end T

structure State where
  pc : Mode
  clock : Nat
  spent : Nat
  left : Nat
  right : Nat
  held : Nat
  parked : Nat
  carry : Nat
  t : T
  via : Tape
  tab : List Bool
  out : Tape
  deriving DecidableEq, Repr

/-- Each pushed symbol keeps only its first component. -/
def keep (z : Bool × Bool) : Bool × Bool := (z.1,z.1)

def step (s : State) : Option State :=
  match s with
  | ⟨.pop .load, c, k, 0, nb, ne, np, g, t, v, tab, o⟩ => some ⟨.pop .recall, c, k, 0, nb, ne, np, g, t, v, tab, o⟩
  | ⟨.pop .take, c, k, na, 0, ne, np, g, t, v, tab, o⟩ => some ⟨.pop .drop, c, k, na, 0, ne, np, g, t, v, tab, o⟩
  | ⟨.pop .return, c, k, na, nb, ne, 0, g, t, v, tab, o⟩ => some ⟨.pop .load, c, k, na, nb, ne, 0, g, t, v, tab, o⟩
  | ⟨.pop .recall, c, k, na, nb, 0, np, g, t, v, tab, o⟩ => some ⟨.done, c, k, na, nb, 0, np, g, t, v, tab, o⟩
  | ⟨.pop r, c+1, k, na, nb, ne, np, g, t, v, tab, o⟩ =>
      match T.src r t with
      | (x,_)::xs => some ⟨.pop r, c, k+1, na, nb, ne, np, g, T.putSrc r t xs, (x,x)::v, tab, o⟩
      | [] => none
  | ⟨.pop r, 0, k, na, nb, ne, np, g, t, v, tab, o⟩ => some ⟨.push r, 0, k, na, nb, ne, np, g, t, v, tab, o⟩
  | ⟨.push r, c, k+1, na, nb, ne, np, g, t, (x,_)::v, tab, o⟩ =>
      some ⟨.push r, c+1, k, na, nb, ne, np, g, T.putDst r t ((x,x)::T.dst r t), v, tab, o⟩
  | ⟨.push .load, c, 0, na+1, nb, ne, np, g, t, [], tab, o⟩ =>
      some ⟨.pop .take, c, 0, na, nb, ne, np, g+1, t, [], tab, o⟩
  | ⟨.push .take, c, 0, na, nb+1, ne, np, g, t, [], tab, o⟩ =>
      some ⟨.read, c, 0, na, nb, ne, np, g+1, t, [], tab, o⟩
  | ⟨.push .park, c, 0, na, nb, ne, np, g+1, t, [], tab, o⟩ =>
      some ⟨.pop .take, c, 0, na, nb, ne, np+1, g, t, [], tab, o⟩
  | ⟨.push .drop, c, 0, na, nb, ne, np, g+1, t, [], tab, o⟩ =>
      some ⟨.pop .return, c, 0, na, nb, ne+1, np, g, t, [], tab, o⟩
  | ⟨.push .return, c, 0, na, nb, ne, np+1, g, t, [], tab, o⟩ =>
      some ⟨.pop .return, c, 0, na, nb+1, ne, np, g, t, [], tab, o⟩
  | ⟨.push .recall, c, 0, na, nb, ne+1, np, g, t, [], tab, o⟩ =>
      some ⟨.pop .recall, c, 0, na+1, nb, ne, np, g, t, [], tab, o⟩
  | ⟨.read, c, k, na, nb, ne, np, g, t, v, false::tab, o⟩ =>
      some ⟨.pop .park, c, k, na, nb, ne, np, g, t, v, tab, o⟩
  | ⟨.read, c, k, na, nb, ne, np, g, t, v, true::tab, o⟩ =>
      some ⟨.cpop .right, c, k, na, nb, ne, np, g, t, v, tab, o⟩
  | ⟨.cpop sd, c+1, k, na, nb, ne, np, g, t, v, tab, o⟩ =>
      match T.reg sd t with
      | (x,_)::xs => some ⟨.cpop sd, c, k+1, na, nb, ne, np, g, T.putReg sd t xs, (x,x)::v, tab, o⟩
      | [] => none
  | ⟨.cpop sd, 0, k, na, nb, ne, np, g, t, v, tab, o⟩ =>
      some ⟨.cpush sd, 0, k, na, nb, ne, np, g, t, v, tab, o⟩
  | ⟨.cpush sd, c, k+1, na, nb, ne, np, g, t, (x,_)::v, tab, o⟩ =>
      some ⟨.cpush sd, c+1, k, na, nb, ne, np, g, T.putReg sd t ((x,x)::T.reg sd t), v, tab, (x,x)::o⟩
  | ⟨.cpush sd, c, 0, na, nb, ne, np, g, t, [], tab, o⟩ =>
      some ⟨.tag2 sd, c, 0, na, nb, ne, np, g, t, [], tab, o⟩
  | ⟨.tag2 .right, c, k, na, nb, ne, np, g, t, v, tab, o⟩ =>
      some ⟨.tag1 .right, c, k, na, nb, ne, np, g, t, v, tab, (false,false)::o⟩
  | ⟨.tag1 .right, c, k, na, nb, ne, np, g, t, v, tab, o⟩ =>
      some ⟨.cpop .left, c, k, na, nb, ne, np, g, t, v, tab, (true,true)::o⟩
  | ⟨.tag2 .left, c, k, na, nb, ne, np, g, t, v, tab, o⟩ =>
      some ⟨.tag1 .left, c, k, na, nb, ne, np, g, t, v, tab, (true,true)::o⟩
  | ⟨.tag1 .left, c, k, na, nb, ne, np, g, t, v, tab, o⟩ =>
      some ⟨.pop .park, c, k, na, nb, ne, np, g, t, v, tab, (true,true)::o⟩
  | _ => none

/-- Clock and count marks, two bits per tape symbol, the table bits,
two bits per output cell and six mode bits. -/
def cells (s : State) :=
  s.clock + s.spent + s.left + s.right + s.held + s.parked + s.carry +
    2*(T.len s.t + s.via.length) + s.tab.length + 2*s.out.length + 6

/-- One cursor move: $p$ pops, the turn, $p$ pushes and the handover. -/
def move (p : Nat) := 2*p+2

/-- One pair without a hit: take the right name, read its entry and park it. -/
def pair (p : Nat) := 2*(move p) + 1

/-- One set entry: both registers copied under their tags. -/
def hit (p : Nat) := 4*p+8

/-- One row: load, the right dictionary, the exit, park, the return of
the right names and its exit. -/
def row (p d' : Nat) := d'*(pair p + move p) + 2*(move p) + 2

/-- One row per left name, the recall of the left dictionary, the two
exits and one copy per set entry. -/
def time (p d d' L : Nat) := d*(row p d') + d*(move p) + 2 + (hit p)*L

/-- The start plus one arc per set entry: the width clock,
the name counts, both dictionaries, the table, the arcs and six mode bits. -/
def space (p d d' : Nat) (tab : List Bool) :=
  p + (d + d') + 2*(d*p + d'*p) + tab.length + (hit p)*tab.count true + 6

/-- The start: both dictionaries, the table, the left load due. -/
def start (p : Nat) (xs ys : List (BitVec p)) (tab : List Bool) : State :=
  ⟨.pop .load, p, 0, xs.length, ys.length, 0, 0, 0,
    ⟨Dict.file xs, Dict.file ys, [], [], [], []⟩, [], tab, []⟩

/-- The halt: both dictionaries restored, the table spent, the arcs on the output. -/
def finish (p : Nat) (xs ys : List (BitVec p)) (o : Tape) : State :=
  ⟨.done, p, 0, xs.length, ys.length, 0, 0, 0,
    ⟨Dict.file xs, Dict.file ys, [], [], [], []⟩, [], [], o⟩

theorem halt (p : Nat) (xs ys : List (BitVec p)) (o : Tape) : step (finish p xs ys o) = none := rfl

theorem retime {n k : Nat} {s u : State} (h : Run step s n u) (e : n = k) : Run step s k u := e ▸ h

theorem Span.retime {K n k : Nat} {s u : State} (h : Span step cells K s n u) (e : n = k) :
    Span step cells K s k u := e ▸ h

theorem entry_copy (x : BitVec p) : Dict.entry x = (word x).map Dict.copy := rfl

theorem length_entry (x : BitVec p) : (word x).length = p := length_word x

theorem keep_copy (u : Word) : ((u.reverse.map Dict.copy).map keep).reverse = u.map Dict.copy := by
  rw [List.map_map, show keep ∘ Dict.copy = Dict.copy from rfl, List.map_reverse, List.reverse_reverse]

/-- The turned name, pushed again, is the entry again. -/
theorem turn (x : BitVec p) :
    (((word x).reverse.map Dict.copy).map keep).reverse = Dict.entry x := by
  rw [keep_copy, entry_copy]

theorem file_cons (x : BitVec p) (ds : List (BitVec p)) : Dict.file (x :: ds) = Dict.entry x ++ Dict.file ds :=
  List.flatMap_cons

theorem file_append (xs zs : List (BitVec p)) : Dict.file (xs ++ zs) = Dict.file xs ++ Dict.file zs :=
  List.flatMap_append

theorem file_nil : Dict.file ([] : List (BitVec p)) = [] := rfl

theorem file_reverse (y : BitVec p) (ys : List (BitVec p)) (b : Tape) :
    Dict.file (y :: ys).reverse ++ b = Dict.file ys.reverse ++ (Dict.entry y ++ b) := by
  rw [List.reverse_cons, file_append, file_cons, file_nil, List.append_nil, ← List.append_assoc]

theorem add_succ_comm (n m : Nat) : n + (m + 1) = n + 1 + m := by omega

theorem start_cells (p : Nat) (xs ys : List (BitVec p)) (tab : List Bool) :
    cells (start p xs ys tab) = p + (xs.length + ys.length) + 2*(xs.length*p + ys.length*p) +
      tab.length + 6 := by
  simp only [cells, start, T.len, Dict.length_file, List.length_nil, Nat.add_zero]
  omega

/-! ### Steps -/

/-- Pop one symbol of a move whose source still has a name due. -/
private theorem pop_step (r : Role) (c k k' na nb ne np g : Nat) (x : Bool) (xs : Tape) (t : T) (v : Tape)
    (tab : List Bool) (o : Tape) (h : T.src r t = (x,x) :: xs) (hd : T.due r na nb ne np g = k'+1) :
    step ⟨.pop r, c+1, k, na, nb, ne, np, g, t, v, tab, o⟩ =
      some ⟨.pop r, c, k+1, na, nb, ne, np, g, T.putSrc r t xs, (x,x)::v, tab, o⟩ := by
  have ht : t = T.putSrc r t ((x,x)::xs) := (T.putSrc_src r t).symm.trans (congrArg (T.putSrc r t) h)
  cases r <;> simp only [T.due] at hd <;> subst hd <;> rw [ht] <;> rfl

/-- The turn of a move whose source still has a name due. -/
private theorem turn_step (r : Role) (k k' na nb ne np g : Nat) (t : T) (v : Tape) (tab : List Bool) (o : Tape)
    (hd : T.due r na nb ne np g = k'+1) :
    step ⟨.pop r, 0, k, na, nb, ne, np, g, t, v, tab, o⟩ =
      some ⟨.push r, 0, k, na, nb, ne, np, g, t, v, tab, o⟩ := by
  cases r <;> simp only [T.due] at hd <;> subst hd <;> rfl

/-- Push one symbol of a move. -/
private theorem push_step (r : Role) (c k na nb ne np g : Nat) (x y : Bool) (v : Tape) (t : T)
    (tab : List Bool) (o : Tape) :
    step ⟨.push r, c, k+1, na, nb, ne, np, g, t, (x,y)::v, tab, o⟩ =
      some ⟨.push r, c+1, k, na, nb, ne, np, g, T.putDst r t ((x,x)::T.dst r t), v, tab, o⟩ := by
  cases r <;> rfl

/-- Pop one symbol of a copy. -/
private theorem cpop_step (s : Side) (c k na nb ne np g : Nat) (x : Bool) (xs : Tape) (t : T) (v : Tape)
    (tab : List Bool) (o : Tape) (h : T.reg s t = (x,x) :: xs) :
    step ⟨.cpop s, c+1, k, na, nb, ne, np, g, t, v, tab, o⟩ =
      some ⟨.cpop s, c, k+1, na, nb, ne, np, g, T.putReg s t xs, (x,x)::v, tab, o⟩ := by
  have ht : t = T.putReg s t ((x,x)::xs) := (T.putReg_reg s t).symm.trans (congrArg (T.putReg s t) h)
  cases s <;> rw [ht] <;> rfl

/-- The turn of a copy's pop phase. -/
private theorem cpop_turn (s : Side) (k na nb ne np g : Nat) (t : T) (v : Tape) (tab : List Bool) (o : Tape) :
    step ⟨.cpop s, 0, k, na, nb, ne, np, g, t, v, tab, o⟩ =
      some ⟨.cpush s, 0, k, na, nb, ne, np, g, t, v, tab, o⟩ := by
  cases s <;> rfl

/-- Push one symbol of a copy: back onto the register and onto the output. -/
private theorem cpush_step (s : Side) (c k na nb ne np g : Nat) (x y : Bool) (v : Tape) (t : T)
    (tab : List Bool) (o : Tape) :
    step ⟨.cpush s, c, k+1, na, nb, ne, np, g, t, (x,y)::v, tab, o⟩ =
      some ⟨.cpush s, c+1, k, na, nb, ne, np, g, T.putReg s t ((x,x)::T.reg s t), v, tab, (x,x)::o⟩ := by
  cases s <;> rfl

/-- The turn of a copy's push phase: the tags are due. -/
private theorem cpush_turn (s : Side) (c na nb ne np g : Nat) (t : T) (tab : List Bool) (o : Tape) :
    step ⟨.cpush s, c, 0, na, nb, ne, np, g, t, [], tab, o⟩ =
      some ⟨.tag2 s, c, 0, na, nb, ne, np, g, t, [], tab, o⟩ := by
  cases s <;> rfl

/-! ### Moves -/

/-- Pop one doubled word from the source of a move onto the turn stack. -/
private theorem popAux (r : Role) (u : Word) : ∀ (v : Tape) (tail : Tape) (t : T) (k k' na nb ne np g : Nat)
    (tab : List Bool) (o : Tape) {K : Nat},
    T.src r t = u.map Dict.copy ++ tail → T.due r na nb ne np g = k'+1 →
    cells ⟨.pop r, u.length, k, na, nb, ne, np, g, t, v, tab, o⟩ ≤ K →
    Span step cells K ⟨.pop r, u.length, k, na, nb, ne, np, g, t, v, tab, o⟩ (u.length+1)
      ⟨.push r, 0, k+u.length, na, nb, ne, np, g, T.putSrc r t tail, u.reverse.map Dict.copy ++ v, tab, o⟩ := by
  induction u with
  | nil =>
    intro v tail t k k' na nb ne np g tab o K hsrc hd le
    have hs : T.src r t = tail := by rw [hsrc]; rfl
    have ht : T.putSrc r t tail = t := by rw [← hs]; exact T.putSrc_src r t
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add, ht]
    exact .next le (turn_step r k k' na nb ne np g t v tab o hd) (.stop le)
  | cons x u ih =>
    intro v tail t k k' na nb ne np g tab o K hsrc hd le
    have hsrc' : T.src r t = (x,x) :: (u.map Dict.copy ++ tail) := by rw [hsrc]; rfl
    have e1 := pop_step r u.length k k' na nb ne np g x (u.map Dict.copy ++ tail) t v tab o hsrc' hd
    have c1 : cells ⟨.pop r, u.length, k+1, na, nb, ne, np, g, T.putSrc r t (u.map Dict.copy ++ tail),
        (x,x)::v, tab, o⟩ ≤ K := by
      have := le
      have hl : t.len = (T.putSrc r t (u.map Dict.copy ++ tail)).len + 1 := T.len_popSrc r t x _ hsrc'
      simp only [cells, List.length_cons] at this ⊢
      omega
    have rest := ih ((x,x)::v) tail (T.putSrc r t (u.map Dict.copy ++ tail)) (k+1) k' na nb ne np g tab o
      (K := K) (T.src_putSrc r t _) hd c1
    rw [T.putSrc_putSrc r t _ _] at rest
    have e3 : ((x::u).reverse.map Dict.copy ++ v : Tape) = u.reverse.map Dict.copy ++ (x,x) :: v := by
      simp [List.reverse_cons, List.map_append, Dict.copy]
    have e4 : k + (List.length (x::u)) = k+1 + u.length := by rw [List.length_cons]; omega
    rw [e4, e3]
    exact Span.retime (.next le e1 rest) (by rw [List.length_cons])

/-- Push the whole turn stack onto the target of a move. -/
private theorem pushAux (r : Role) (v : Tape) : ∀ (d : Tape) (t : T) (c k na nb ne np g : Nat)
    (tab : List Bool) (o : Tape) {K : Nat},
    T.dst r t = d → cells ⟨.push r, c, k+v.length, na, nb, ne, np, g, t, v, tab, o⟩ ≤ K →
    Span step cells K ⟨.push r, c, k+v.length, na, nb, ne, np, g, t, v, tab, o⟩ (v.length)
      ⟨.push r, c+v.length, k, na, nb, ne, np, g, T.putDst r t ((v.map keep).reverse ++ d), [], tab, o⟩ := by
  induction v with
  | nil =>
    intro d t c k na nb ne np g tab o K hdst le
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    rw [← hdst, T.putDst_dst]
    exact .stop le
  | cons z v ih =>
    intro d t c k na nb ne np g tab o K hdst le
    obtain ⟨x, y⟩ := z
    have e1 := push_step r c (k + v.length) na nb ne np g x y v t tab o
    rw [hdst] at e1
    have hl : (T.putDst r t ((x,x)::d)).len = t.len + 1 := T.len_pushDst r t x d hdst
    have c1 : cells ⟨.push r, c+1, k+v.length, na, nb, ne, np, g, T.putDst r t ((x,x)::d), v, tab, o⟩ ≤ K := by
      have := le
      simp only [cells, List.length_cons, hl] at this ⊢
      omega
    have rest := ih ((x,x)::d) (T.putDst r t ((x,x)::d)) (c+1) k na nb ne np g tab o (K := K)
      (T.dst_putDst r t _) c1
    rw [T.putDst_putDst r t _ _] at rest
    have e3 : (((x,y) :: v).map keep).reverse ++ d = (v.map keep).reverse ++ (x,x) :: d := by
      simp [keep]
    have e4 : k + ((x,y) :: v).length = k + v.length + 1 := by rw [List.length_cons]; omega
    have e5 : c + ((x,y) :: v).length = c + v.length + 1 := by rw [List.length_cons]; omega
    have e6 : c + v.length + 1 = c + 1 + v.length := Nat.add_right_comm c v.length 1
    rw [e4] at le
    rw [e4, e5, e3, e6]
    exact Span.retime (.next le e1 rest) (by rw [List.length_cons])

/-- One move without its handover: the top name leaves the source and
arrives on the target in $2p+1$ steps. -/
private theorem moveSpan (r : Role) (x : BitVec p) (tail d : Tape) (t : T) (k' na nb ne np g : Nat)
    (tab : List Bool) (o : Tape) {K : Nat}
    (hsrc : T.src r t = Dict.entry x ++ tail) (hdst : T.dst r t = d) (hd : T.due r na nb ne np g = k'+1)
    (le : cells ⟨.pop r, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ ≤ K) :
    Span step cells K ⟨.pop r, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ (2*p+1)
      ⟨.push r, p, 0, na, nb, ne, np, g, T.putDst r (T.putSrc r t tail) (Dict.entry x ++ d), [], tab, o⟩ := by
  have h1 : Span step cells K ⟨.pop r, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ (p+1)
      ⟨.push r, 0, p, na, nb, ne, np, g, T.putSrc r t tail, (word x).reverse.map Dict.copy, tab, o⟩ := by
    have le' : cells ⟨.pop r, (word x).length, 0, na, nb, ne, np, g, t, [], tab, o⟩ ≤ K := by
      rw [length_entry x]
      exact le
    have h := popAux r (word x) [] tail t 0 k' na nb ne np g tab o (K := K)
      (by rw [hsrc, entry_copy]) hd le'
    rw [length_entry x] at h
    simpa only [Nat.zero_add, List.append_nil] using h
  have c1 := h1.bound h1.run (Nat.le_refl _)
  have h2 : Span step cells K ⟨.push r, 0, p, na, nb, ne, np, g, T.putSrc r t tail,
      (word x).reverse.map Dict.copy, tab, o⟩ p
      ⟨.push r, p, 0, na, nb, ne, np, g, T.putDst r (T.putSrc r t tail) (Dict.entry x ++ d), [], tab, o⟩ := by
    have h := pushAux r ((word x).reverse.map Dict.copy) d (T.putSrc r t tail) 0 0 na nb ne np g tab o
      (K := K) (by rw [T.dst_putSrc]; exact hdst)
      (by simpa only [Nat.zero_add, List.length_map, List.length_reverse, length_entry x] using c1)
    rw [List.length_map, List.length_reverse, length_entry x, turn] at h
    simpa only [Nat.zero_add] using h
  exact Span.retime (h1.append h2) (by omega)

/-! ### Copies -/

/-- Pop the register onto the turn stack. -/
private theorem cpopAux (s : Side) (u : Word) : ∀ (v : Tape) (t : T) (k na nb ne np g : Nat)
    (tab : List Bool) (o : Tape) {K : Nat},
    T.reg s t = u.map Dict.copy →
    cells ⟨.cpop s, u.length, k, na, nb, ne, np, g, t, v, tab, o⟩ ≤ K →
    Span step cells K ⟨.cpop s, u.length, k, na, nb, ne, np, g, t, v, tab, o⟩ (u.length+1)
      ⟨.cpush s, 0, k+u.length, na, nb, ne, np, g, T.putReg s t [], u.reverse.map Dict.copy ++ v, tab, o⟩ := by
  induction u with
  | nil =>
    intro v t k na nb ne np g tab o K hreg le
    have hr : T.reg s t = [] := by rw [hreg]; rfl
    have ht : T.putReg s t [] = t := by rw [← hr]; exact T.putReg_reg s t
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add, ht]
    exact .next le (cpop_turn s k na nb ne np g t v tab o) (.stop le)
  | cons x u ih =>
    intro v t k na nb ne np g tab o K hreg le
    have hreg' : T.reg s t = (x,x) :: (u.map Dict.copy) := by rw [hreg]; rfl
    have e1 := cpop_step s u.length k na nb ne np g x (u.map Dict.copy) t v tab o hreg'
    have c1 : cells ⟨.cpop s, u.length, k+1, na, nb, ne, np, g, T.putReg s t (u.map Dict.copy),
        (x,x)::v, tab, o⟩ ≤ K := by
      have := le
      have hl : t.len = (T.putReg s t (u.map Dict.copy)).len + 1 := T.len_popReg s t x _ hreg'
      simp only [cells, List.length_cons] at this ⊢
      omega
    have rest := ih ((x,x)::v) (T.putReg s t (u.map Dict.copy)) (k+1) na nb ne np g tab o
      (K := K) (T.reg_putReg s t _) c1
    rw [T.putReg_putReg s t _ _] at rest
    have e3 : ((x::u).reverse.map Dict.copy ++ v : Tape) = u.reverse.map Dict.copy ++ (x,x) :: v := by
      simp [List.reverse_cons, List.map_append, Dict.copy]
    have e4 : k + (List.length (x::u)) = k+1 + u.length := by rw [List.length_cons]; omega
    rw [e4, e3]
    exact Span.retime (.next le e1 rest) (by rw [List.length_cons])

/-- Push the turn stack back onto the register and, in lockstep, onto the output. -/
private theorem cpushAux (s : Side) (v : Tape) : ∀ (d : Tape) (t : T) (c k na nb ne np g : Nat)
    (tab : List Bool) (o : Tape) {K : Nat},
    T.reg s t = d → cells ⟨.cpush s, c, k+v.length, na, nb, ne, np, g, t, v, tab, o⟩ + 2*v.length ≤ K →
    Span step cells K ⟨.cpush s, c, k+v.length, na, nb, ne, np, g, t, v, tab, o⟩ (v.length)
      ⟨.cpush s, c+v.length, k, na, nb, ne, np, g, T.putReg s t ((v.map keep).reverse ++ d), [],
        tab, (v.map keep).reverse ++ o⟩ := by
  induction v with
  | nil =>
    intro d t c k na nb ne np g tab o K hreg le
    have ht : T.putReg s t d = t := by rw [← hreg]; exact T.putReg_reg s t
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero, ht]
    exact .stop (by omega)
  | cons z v ih =>
    intro d t c k na nb ne np g tab o K hreg le
    obtain ⟨x, y⟩ := z
    have e1 := cpush_step s c (k + v.length) na nb ne np g x y v t tab o
    rw [hreg] at e1
    have hl : (T.putReg s t ((x,x)::d)).len = t.len + 1 := T.len_pushReg s t x d hreg
    have c1 : cells ⟨.cpush s, c+1, k+v.length, na, nb, ne, np, g, T.putReg s t ((x,x)::d), v, tab,
        (x,x)::o⟩ + 2*v.length ≤ K := by
      have := le
      simp only [cells, List.length_cons, hl] at this ⊢
      omega
    have rest := ih ((x,x)::d) (T.putReg s t ((x,x)::d)) (c+1) k na nb ne np g tab ((x,x)::o) (K := K)
      (T.reg_putReg s t _) c1
    rw [T.putReg_putReg s t _ _] at rest
    have e3 : (((x,y) :: v).map keep).reverse ++ d = (v.map keep).reverse ++ (x,x) :: d := by
      simp [keep]
    have e4 : k + ((x,y) :: v).length = k + v.length + 1 := by rw [List.length_cons]; omega
    have e5 : c + ((x,y) :: v).length = c + v.length + 1 := by rw [List.length_cons]; omega
    have e6 : c + v.length + 1 = c + 1 + v.length := Nat.add_right_comm c v.length 1
    have e7 : (List.map keep ((x,y) :: v)).reverse ++ o = (List.map keep v).reverse ++ (x,x) :: o := by
      simp [keep]
    rw [e4] at le
    rw [e4, e5, e3, e7, e6]
    exact Span.retime (.next (by omega) e1 rest) (by rw [List.length_cons])

/-- Copy one register onto the output through the turn stack and restore
it: $2p+2$ steps, then the tags are due. The output gains $2p$ bits. -/
private theorem copySpan (s : Side) (x : BitVec p) (t : T) (na nb ne np g : Nat) (tab : List Bool) (o : Tape)
    {K : Nat} (hreg : T.reg s t = Dict.entry x)
    (le : cells ⟨.cpop s, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ + 2*p ≤ K) :
    Span step cells K ⟨.cpop s, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ (2*p+2)
      ⟨.tag2 s, p, 0, na, nb, ne, np, g, t, [], tab, Dict.entry x ++ o⟩ := by
  have h1 : Span step cells K ⟨.cpop s, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ (p+1)
      ⟨.cpush s, 0, p, na, nb, ne, np, g, T.putReg s t [], (word x).reverse.map Dict.copy, tab, o⟩ := by
    have h := cpopAux s (word x) [] t 0 na nb ne np g tab o (K := K) (by rw [hreg, entry_copy])
      (by rw [length_entry x]; omega)
    rw [length_entry x] at h
    simpa only [Nat.zero_add, List.append_nil] using h
  have ceq : cells ⟨.cpush s, 0, p, na, nb, ne, np, g, T.putReg s t [], (word x).reverse.map Dict.copy,
      tab, o⟩ = cells ⟨.cpop s, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ := by
    have hl : (T.reg s t).length = p := by rw [hreg, Dict.length_entry]
    have hv : ((word x).reverse.map Dict.copy).length = p := by
      rw [List.length_map, List.length_reverse, length_entry]
    cases s <;> simp only [cells, T.len, T.putReg, T.reg, List.length_nil, Nat.zero_add, hv] at hl ⊢ <;>
      omega
  have h2 : Span step cells K ⟨.cpush s, 0, p, na, nb, ne, np, g, T.putReg s t [],
      (word x).reverse.map Dict.copy, tab, o⟩ p
      ⟨.cpush s, p, 0, na, nb, ne, np, g, t, [], tab, Dict.entry x ++ o⟩ := by
    have le2 : cells ⟨.cpush s, 0, 0 + ((word x).reverse.map Dict.copy).length, na, nb, ne, np, g,
        T.putReg s t [], (word x).reverse.map Dict.copy, tab, o⟩ +
        2 * ((word x).reverse.map Dict.copy).length ≤ K := by
      rw [List.length_map, List.length_reverse, length_entry x, Nat.zero_add, ceq]
      omega
    have h := cpushAux s ((word x).reverse.map Dict.copy) [] (T.putReg s t []) 0 0 na nb ne np g tab o
      (K := K) (T.reg_putReg s t _) le2
    rw [List.length_map, List.length_reverse, length_entry x, turn, T.putReg_putReg] at h
    rw [← hreg, List.append_nil, T.putReg_reg, hreg] at h
    simpa only [Nat.zero_add] using h
  have c2 := h2.bound h2.run (Nat.le_refl _)
  exact Span.retime (h1.append (h2.append (.next c2 (cpush_turn s p na nb ne np g t tab (Dict.entry x ++ o))
    (.stop c2)))) (by omega)

theorem copy_cells (s : Side) (x : BitVec p) (t : T) (na nb ne np g : Nat) (tab : List Bool) (o : Tape) :
    cells ⟨.tag2 s, p, 0, na, nb, ne, np, g, t, [], tab, Dict.entry x ++ o⟩ =
      cells ⟨.cpop s, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ + 2*p := by
  simp only [cells, T.len, List.length_append, Dict.length_entry]
  omega

/-- The two tag cells of the input node. -/
private theorem tagRight (p : Nat) (t : T) (na nb ne np g : Nat) (tab : List Bool) (o : Tape) {K : Nat}
    (le : cells ⟨.tag2 .right, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ + 4 ≤ K) :
    Span step cells K ⟨.tag2 .right, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ 2
      ⟨.cpop .left, p, 0, na, nb, ne, np, g, t, [], tab, tag (Node.input 0) ++ o⟩ := by
  have c0 : cells ⟨.tag2 .right, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ ≤ K := by
    have := le
    simp only [cells, List.length_nil] at this ⊢
    omega
  have c1 : cells ⟨.tag1 .right, p, 0, na, nb, ne, np, g, t, [], tab, (false,false)::o⟩ ≤ K := by
    have := le
    simp only [cells, List.length_nil, List.length_cons] at this ⊢
    omega
  have c2 : cells ⟨.cpop .left, p, 0, na, nb, ne, np, g, t, [], tab, tag (Node.input 0) ++ o⟩ ≤ K := by
    have := le
    simp only [cells, tag, List.length_nil, List.length_cons, List.length_append] at this ⊢
    omega
  exact .next c0 rfl (.next c1 rfl (.stop c2))

/-- The two tag cells of the output node. -/
private theorem tagLeft (p : Nat) (t : T) (na nb ne np g : Nat) (tab : List Bool) (o : Tape) {K : Nat}
    (le : cells ⟨.tag2 .left, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ + 4 ≤ K) :
    Span step cells K ⟨.tag2 .left, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ 2
      ⟨.pop .park, p, 0, na, nb, ne, np, g, t, [], tab, tag (Node.output 0) ++ o⟩ := by
  have c0 : cells ⟨.tag2 .left, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ ≤ K := by
    have := le
    simp only [cells, List.length_nil] at this ⊢
    omega
  have c1 : cells ⟨.tag1 .left, p, 0, na, nb, ne, np, g, t, [], tab, (true,true)::o⟩ ≤ K := by
    have := le
    simp only [cells, List.length_nil, List.length_cons] at this ⊢
    omega
  have c2 : cells ⟨.pop .park, p, 0, na, nb, ne, np, g, t, [], tab, tag (Node.output 0) ++ o⟩ ≤ K := by
    have := le
    simp only [cells, tag, List.length_nil, List.length_cons, List.length_append] at this ⊢
    omega
  exact .next c0 rfl (.next c1 rfl (.stop c2))

theorem tag_cells (p : Nat) (s : Side) (pc : Mode) (t : T) (na nb ne np g : Nat) (tab : List Bool) (o : Tape)
    (c : Tape) (hc : c.length = 2) :
    cells ⟨pc, p, 0, na, nb, ne, np, g, t, [], tab, c ++ o⟩ =
      cells ⟨.tag2 s, p, 0, na, nb, ne, np, g, t, [], tab, o⟩ + 4 := by
  simp only [cells, List.length_append, hc]
  omega

/-! ### Pairs -/

/-- Take the top right name into the right register; the read is due. -/
private theorem takeSpan (x y : BitVec p) (a bt f e : Tape) (na nb ne np g : Nat) (tab : List Bool) (o : Tape)
    {K : Nat}
    (le : cells ⟨.pop .take, p, 0, na, nb+1, ne, np, g, ⟨a, Dict.entry y ++ bt, f, e, Dict.entry x, []⟩,
      [], tab, o⟩ ≤ K) :
    Span step cells K ⟨.pop .take, p, 0, na, nb+1, ne, np, g, ⟨a, Dict.entry y ++ bt, f, e, Dict.entry x, []⟩,
      [], tab, o⟩ (move p)
      ⟨.read, p, 0, na, nb, ne, np, g+1, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab, o⟩ := by
  have h1 : Span step cells K ⟨.pop .take, p, 0, na, nb+1, ne, np, g,
      ⟨a, Dict.entry y ++ bt, f, e, Dict.entry x, []⟩, [], tab, o⟩ (2*p+1)
      ⟨.push .take, p, 0, na, nb+1, ne, np, g, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab, o⟩ := by
    simpa only [T.putSrc, T.putDst, List.append_nil] using
      moveSpan .take y bt [] _ nb na (nb+1) ne np g tab o rfl rfl rfl le
  have c1 := h1.bound h1.run (Nat.le_refl _)
  have c2 : cells ⟨.read, p, 0, na, nb, ne, np, g+1, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab, o⟩ ≤ K := by
    have := c1
    simp only [cells, T.len, Dict.length_entry, List.length_nil] at this ⊢
    omega
  exact Span.retime (h1.append (.next c1 rfl (.stop c2))) (by unfold move; omega)

/-- Park the right register above the parked right names; the next right
name is due. -/
private theorem parkSpan (x y : BitVec p) (a bt f e : Tape) (na nb ne np g : Nat) (tab : List Bool) (o : Tape)
    {K : Nat}
    (le : cells ⟨.pop .park, p, 0, na, nb, ne, np, g+1, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab, o⟩ ≤ K) :
    Span step cells K ⟨.pop .park, p, 0, na, nb, ne, np, g+1, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩,
      [], tab, o⟩ (move p)
      ⟨.pop .take, p, 0, na, nb, ne, np+1, g, ⟨a, bt, Dict.entry y ++ f, e, Dict.entry x, []⟩, [], tab, o⟩ := by
  have h1 : Span step cells K ⟨.pop .park, p, 0, na, nb, ne, np, g+1,
      ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab, o⟩ (2*p+1)
      ⟨.push .park, p, 0, na, nb, ne, np, g+1, ⟨a, bt, Dict.entry y ++ f, e, Dict.entry x, []⟩, [], tab, o⟩ := by
    simpa only [T.putSrc, T.putDst, List.append_nil] using
      moveSpan .park y [] f _ g na nb ne np (g+1) tab o (by simp only [T.src, List.append_nil]) rfl rfl le
  have c1 := h1.bound h1.run (Nat.le_refl _)
  have c2 : cells ⟨.pop .take, p, 0, na, nb, ne, np+1, g, ⟨a, bt, Dict.entry y ++ f, e, Dict.entry x, []⟩,
      [], tab, o⟩ ≤ K := by
    have := c1
    simp only [cells] at this ⊢
    omega
  exact Span.retime (h1.append (.next c1 rfl (.stop c2))) (by unfold move; omega)

set_option maxHeartbeats 2000000 in
/-- Copy both registers onto the output under their tags and restore
them; the park is due. -/
private theorem hitSpan (x y : BitVec p) (a bt f e : Tape) (na nb ne np g : Nat) (tab : List Bool) (o : Tape)
    {K : Nat}
    (le : cells ⟨.cpop .right, p, 0, na, nb, ne, np, g, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab, o⟩ +
      hit p ≤ K) :
    Span step cells K ⟨.cpop .right, p, 0, na, nb, ne, np, g, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab, o⟩
      (hit p)
      ⟨.pop .park, p, 0, na, nb, ne, np, g, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab,
        arc p x y ++ o⟩ := by
  have ule := le
  simp only [cells, T.len, Dict.length_entry, hit] at ule
  have hr : T.reg .right ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ = Dict.entry y := rfl
  have hl : T.reg .left ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ = Dict.entry x := rfl
  have c1 : Span step cells K ⟨.cpop .right, p, 0, na, nb, ne, np, g, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩,
      [], tab, o⟩ (2*p+2)
      ⟨.tag2 .right, p, 0, na, nb, ne, np, g, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab,
        Dict.entry y ++ o⟩ := copySpan .right y ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ na nb ne np g tab o hr (by
    simp only [cells, T.len, Dict.length_entry]
    omega)
  have c2 : Span step cells K ⟨.tag2 .right, p, 0, na, nb, ne, np, g, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩,
      [], tab, Dict.entry y ++ o⟩ 2
      ⟨.cpop .left, p, 0, na, nb, ne, np, g, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab,
        tag (Node.input y.toNat) ++ Dict.entry y ++ o⟩ := by
    have h := copy_cells .right y ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ na nb ne np g tab o
    simp only [cells, T.len, List.length_append, Dict.length_entry] at h
    exact tagRight p ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ na nb ne np g tab (Dict.entry y ++ o) (K := K) (by
      simp only [cells, T.len, List.length_append, Dict.length_entry]
      omega)
  have c3 : Span step cells K ⟨.cpop .left, p, 0, na, nb, ne, np, g, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩,
      [], tab, tag (Node.input y.toNat) ++ Dict.entry y ++ o⟩ (2*p+2)
      ⟨.tag2 .left, p, 0, na, nb, ne, np, g, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab,
        Dict.entry x ++ (tag (Node.input y.toNat) ++ Dict.entry y ++ o)⟩ :=
    copySpan .left x ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ na nb ne np g tab _ hl (by
      have h1 := copy_cells .right y ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ na nb ne np g tab o
      have h2 := tag_cells p .right (Mode.cpop Side.left) ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ na nb ne np g tab o
        (tag (Node.input y.toNat)) (length_tag _)
      simp only [cells, T.len, List.length_append, Dict.length_entry] at h1 h2
      simp only [cells, T.len, List.length_append, Dict.length_entry, length_tag]
      omega)
  have c4 : Span step cells K ⟨.tag2 .left, p, 0, na, nb, ne, np, g, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩,
      [], tab, Dict.entry x ++ (tag (Node.input y.toNat) ++ Dict.entry y ++ o)⟩ 2
      ⟨.pop .park, p, 0, na, nb, ne, np, g, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab,
        arc p x y ++ o⟩ := by
    have h := tagLeft p ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ na nb ne np g tab
      (Dict.entry x ++ (tag (Node.input y.toNat) ++ Dict.entry y ++ o)) (K := K) (by
      have h1 := copy_cells .right y ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ na nb ne np g tab o
      have h2 := tag_cells p .right (Mode.cpop Side.left) ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ na nb ne np g tab o
        (tag (Node.input y.toNat)) (length_tag _)
      have h3 := copy_cells .left x ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ na nb ne np g tab (tag (Node.input y.toNat) ++ Dict.entry y ++ o)
      simp only [cells, T.len, List.length_append, Dict.length_entry] at h1 h2 h3
      simp only [cells, T.len, List.length_append, Dict.length_entry, length_tag]
      omega)
    simpa only [arc, node, tag, name_output, name_input, List.append_assoc] using h
  exact Span.retime ((c1.append c2).append (c3.append c4)) (by unfold hit; omega)

/-- One pair without a hit: take the right name, read a clear entry and
park the right name. -/
private theorem pairMiss (x y : BitVec p) (a bt f e : Tape) (na nb ne np g : Nat) (tab : List Bool) (o : Tape)
    {K : Nat}
    (le : cells ⟨.pop .take, p, 0, na, nb+1, ne, np, g, ⟨a, Dict.entry y ++ bt, f, e, Dict.entry x, []⟩,
      [], false :: tab, o⟩ ≤ K) :
    Span step cells K ⟨.pop .take, p, 0, na, nb+1, ne, np, g, ⟨a, Dict.entry y ++ bt, f, e, Dict.entry x, []⟩,
      [], false :: tab, o⟩ (pair p)
      ⟨.pop .take, p, 0, na, nb, ne, np+1, g, ⟨a, bt, Dict.entry y ++ f, e, Dict.entry x, []⟩, [], tab, o⟩ := by
  have tk := takeSpan x y a bt f e na nb ne np g (false :: tab) o (K := K) le
  have ct := tk.bound tk.run (Nat.le_refl _)
  have e2 : step ⟨.read, p, 0, na, nb, ne, np, g+1, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [],
      false :: tab, o⟩ = some ⟨.pop .park, p, 0, na, nb, ne, np, g+1, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩,
      [], tab, o⟩ := rfl
  have c2 : cells ⟨.pop .park, p, 0, na, nb, ne, np, g+1, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab, o⟩ ≤ K := by
    have hct := ct
    have hle := le
    simp only [cells, T.len, List.length_append, Dict.length_entry, List.length_cons] at hct hle ⊢
    have hc : T.len ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ = T.len ⟨a, Dict.entry y ++ bt, f, e, Dict.entry x, []⟩ := by
      simp only [T.len, List.length_append, Dict.length_entry, List.length_nil]
      omega
    simp only [T.len, List.length_append, Dict.length_entry] at hc ⊢
    omega
  have pk := parkSpan x y a bt f e na nb ne np g tab o (K := K) c2
  exact Span.retime (tk.append (.next ct e2 pk)) (by unfold pair move; omega)

/-- One pair with a hit: the two registers are copied onto the output
under their tags before the right name is parked. -/
private theorem pairHit (x y : BitVec p) (a bt f e : Tape) (na nb ne np g : Nat) (tab : List Bool) (o : Tape)
    {K : Nat}
    (le : cells ⟨.pop .take, p, 0, na, nb+1, ne, np, g, ⟨a, Dict.entry y ++ bt, f, e, Dict.entry x, []⟩,
      [], true :: tab, o⟩ + hit p ≤ K) :
    Span step cells K ⟨.pop .take, p, 0, na, nb+1, ne, np, g, ⟨a, Dict.entry y ++ bt, f, e, Dict.entry x, []⟩,
      [], true :: tab, o⟩ (pair p + hit p)
      ⟨.pop .take, p, 0, na, nb, ne, np+1, g, ⟨a, bt, Dict.entry y ++ f, e, Dict.entry x, []⟩, [], tab,
        arc p x y ++ o⟩ := by
  have tk := takeSpan x y a bt f e na nb ne np g (true :: tab) o (K := K) (Nat.le_trans (Nat.le_add_right _ _) le)
  have ct := tk.bound tk.run (Nat.le_refl _)
  have e2 : step ⟨.read, p, 0, na, nb, ne, np, g+1, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [],
      true :: tab, o⟩ = some ⟨.cpop .right, p, 0, na, nb, ne, np, g+1, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩,
      [], tab, o⟩ := rfl
  have c2 : cells ⟨.cpop .right, p, 0, na, nb, ne, np, g+1, ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩, [], tab, o⟩ +
      hit p ≤ K := by
    have hle := le
    simp only [cells, T.len, List.length_append, Dict.length_entry, List.length_cons] at hle ⊢
    have hc : T.len ⟨a, bt, f, e, Dict.entry x, Dict.entry y⟩ = T.len ⟨a, Dict.entry y ++ bt, f, e, Dict.entry x, []⟩ := by
      simp only [T.len, List.length_append, Dict.length_entry, List.length_nil]
      omega
    simp only [T.len, List.length_append, Dict.length_entry] at hc ⊢
    omega
  have hs := hitSpan x y a bt f e na nb ne np (g+1) tab o (K := K) c2
  have ch := hs.bound hs.run (Nat.le_refl _)
  have pk := parkSpan x y a bt f e na nb ne np g tab (arc p x y ++ o) (K := K) ch
  exact Span.retime (tk.append (.next ct e2 (hs.append pk))) (by unfold pair hit; omega)

/-- A clear entry costs one table bit. -/
theorem pair_miss_cells (x y : BitVec p) (a bt f e : Tape) (na nb ne np g : Nat) (tab : List Bool) (o : Tape) :
    cells ⟨.pop .take, p, 0, na, nb, ne, np+1, g, ⟨a, bt, Dict.entry y ++ f, e, Dict.entry x, []⟩, [], tab, o⟩ + 1 =
      cells ⟨.pop .take, p, 0, na, nb+1, ne, np, g, ⟨a, Dict.entry y ++ bt, f, e, Dict.entry x, []⟩, [], false :: tab, o⟩ := by
  simp only [cells, T.len, List.length_append, Dict.length_entry, List.length_cons]
  omega

/-- A set entry costs one table bit and leaves one arc. -/
theorem pair_hit_cells (x y : BitVec p) (a bt f e : Tape) (na nb ne np g : Nat) (tab : List Bool) (o : Tape) :
    cells ⟨.pop .take, p, 0, na, nb, ne, np+1, g, ⟨a, bt, Dict.entry y ++ f, e, Dict.entry x, []⟩, [], tab,
        arc p x y ++ o⟩ + 1 =
      cells ⟨.pop .take, p, 0, na, nb+1, ne, np, g, ⟨a, Dict.entry y ++ bt, f, e, Dict.entry x, []⟩, [], true :: tab, o⟩ +
      hit p := by
  simp only [cells, T.len, List.length_append, Dict.length_entry, List.length_cons, length_arc, hit]
  omega

/-- The arc of a hit sits below the later arcs of its row. -/
theorem flat_reverse_cons (p : Nat) (x y : BitVec p) (as : List (Node × Node)) (o : Tape) :
    flat p ((Node.output x.toNat, Node.input y.toNat) :: as).reverse ++ o =
      flat p as.reverse ++ (arc p x y ++ o) := by
  simp only [List.reverse_cons, flat, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    arc, node, name_output, name_input, List.append_assoc]

/-! ### Rows -/

/-- One row: the right dictionary is consumed onto the parked tape, one
entry is read per name, and the row ends in its exit. -/
private theorem rowAux (adj : Nat → Nat → Bool) (x : BitVec p) (ys : List (BitVec p)) : ∀ (a f e : Tape)
    (na ne np g : Nat) (rest : List Bool) (o : Tape) {K : Nat},
    cells ⟨.pop .take, p, 0, na, ys.length, ne, np, g, ⟨a, Dict.file ys, f, e, Dict.entry x, []⟩, [],
      bits adj x ys ++ rest, o⟩ + hit p * (bits adj x ys).count true ≤ K →
    Span step cells K ⟨.pop .take, p, 0, na, ys.length, ne, np, g, ⟨a, Dict.file ys, f, e, Dict.entry x, []⟩, [],
        bits adj x ys ++ rest, o⟩
      (ys.length * pair p + hit p * (bits adj x ys).count true + 1)
      ⟨.pop .drop, p, 0, na, 0, ne, np + ys.length, g, ⟨a, [], Dict.file ys.reverse ++ f, e, Dict.entry x, []⟩, [],
        rest, flat p (outgo adj x ys).reverse ++ o⟩ := by
  induction ys with
  | nil =>
    intro a f e na ne np g rest o K le
    simp only [bits, outgo, List.map_nil, List.filter_nil, flat, List.flatMap_nil, List.reverse_nil,
      List.nil_append, List.length_nil, file_nil, List.count_nil, Nat.mul_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_add] at le ⊢
    exact .next le rfl (.stop le)
  | cons y ys ih =>
    intro a f e na ne np g rest o K le
    cases hb : adj x.toNat y.toNat || adj y.toNat x.toNat with
    | false =>
      have hb' : bits adj x (y :: ys) = false :: bits adj x ys := by simp [bits, hb]
      have ho : outgo adj x (y :: ys) = outgo adj x ys := by simp [outgo, hb]
      have hc' : (bits adj x (y :: ys)).count true = (bits adj x ys).count true := by
        rw [hb', List.count_cons]
        simp
      have hb'' : bits adj x (y :: ys) ++ rest = false :: (bits adj x ys ++ rest) := by simp [hb']
      rw [hc', hb'', List.length_cons, file_cons] at le
      rw [hc', hb'', ho, List.length_cons, file_cons, file_reverse y ys f]
      have ps := pairMiss x y a (Dict.file ys) f e na ys.length ne np g (bits adj x ys ++ rest) o (K := K)
        (Nat.le_trans (Nat.le_add_right _ _) le)
      have cp := pair_miss_cells x y a (Dict.file ys) f e na ys.length ne np g (bits adj x ys ++ rest) o
      have ih' := ih a (Dict.entry y ++ f) e na ne (np+1) g rest o (K := K) (by omega)
      rw [add_succ_comm np ys.length]
      exact Span.retime (ps.append ih') (by rw [Nat.add_mul, Nat.one_mul]; omega)
    | true =>
      have hb' : bits adj x (y :: ys) = true :: bits adj x ys := by simp [bits, hb]
      have ho : outgo adj x (y :: ys) = (Node.output x.toNat, Node.input y.toNat) :: outgo adj x ys := by
        simp [outgo, hb]
      have hc' : (bits adj x (y :: ys)).count true = (bits adj x ys).count true + 1 := by
        rw [hb', List.count_cons]
        simp
      have hb'' : bits adj x (y :: ys) ++ rest = true :: (bits adj x ys ++ rest) := by simp [hb']
      rw [hc', hb'', Nat.mul_add, Nat.mul_one, List.length_cons, file_cons] at le
      rw [hc', hb'', ho, List.length_cons, file_cons, file_reverse y ys f, flat_reverse_cons]
      have ps := pairHit x y a (Dict.file ys) f e na ys.length ne np g (bits adj x ys ++ rest) o (K := K)
        (by omega)
      have cp := pair_hit_cells x y a (Dict.file ys) f e na ys.length ne np g (bits adj x ys ++ rest) o
      have ih' := ih a (Dict.entry y ++ f) e na ne (np+1) g rest (arc p x y ++ o) (K := K) (by omega)
      rw [add_succ_comm np ys.length]
      exact Span.retime (ps.append ih') (by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega)

/-- One return: the top parked right name returns onto the right
dictionary; the next return is due. -/
private theorem returnSpan (x : BitVec p) (ws : List (BitVec p)) (a b f e : Tape) (na nb ne np : Nat)
    (tab : List Bool) (o : Tape) {K : Nat}
    (le : cells ⟨.pop .return, p, 0, na, nb, ne, np+1, 0, ⟨a, b, Dict.entry x ++ Dict.file ws ++ f, e, [], []⟩,
      [], tab, o⟩ ≤ K) :
    Span step cells K ⟨.pop .return, p, 0, na, nb, ne, np+1, 0, ⟨a, b, Dict.entry x ++ Dict.file ws ++ f, e, [], []⟩,
      [], tab, o⟩ (move p)
      ⟨.pop .return, p, 0, na, nb+1, ne, np, 0, ⟨a, Dict.entry x ++ b, Dict.file ws ++ f, e, [], []⟩, [], tab, o⟩ := by
  have h1 : Span step cells K ⟨.pop .return, p, 0, na, nb, ne, np+1, 0,
      ⟨a, b, Dict.entry x ++ Dict.file ws ++ f, e, [], []⟩, [], tab, o⟩ (2*p+1)
      ⟨.push .return, p, 0, na, nb, ne, np+1, 0, ⟨a, Dict.entry x ++ b, Dict.file ws ++ f, e, [], []⟩, [], tab, o⟩ := by
    simpa only [T.putSrc, T.putDst, List.append_nil] using
      moveSpan .return x (Dict.file ws ++ f) b _ np na nb ne (np+1) 0 tab o (by simp only [T.src, List.append_assoc]) rfl rfl le
  have c1 := h1.bound h1.run (Nat.le_refl _)
  have c2 : cells ⟨.pop .return, p, 0, na, nb+1, ne, np, 0, ⟨a, Dict.entry x ++ b, Dict.file ws ++ f, e, [], []⟩,
      [], tab, o⟩ ≤ K := by
    have := c1
    simp only [cells] at this ⊢
    omega
  exact Span.retime (h1.append (.next c1 rfl (.stop c2))) (by unfold move; omega)

/-- The parked right names, top first, return onto the right dictionary
above the names already there. The last one triggers the exit. -/
private theorem returnAux (ws : List (BitVec p)) : ∀ (na nb ne : Nat) (a b f e : Tape) (tab : List Bool) (o : Tape) {K : Nat},
    cells ⟨.pop .return, p, 0, na, nb, ne, ws.length, 0, ⟨a, b, Dict.file ws ++ f, e, [], []⟩, [], tab, o⟩ ≤ K →
    Span step cells K ⟨.pop .return, p, 0, na, nb, ne, ws.length, 0, ⟨a, b, Dict.file ws ++ f, e, [], []⟩, [], tab, o⟩
      (ws.length * move p + 1)
      ⟨.pop .load, p, 0, na, nb + ws.length, ne, 0, 0, ⟨a, Dict.file ws.reverse ++ b, f, e, [], []⟩, [], tab, o⟩ := by
  induction ws with
  | nil =>
    intro na nb ne a b f e tab o K le
    simp only [List.length_nil, file_nil, List.reverse_nil, List.nil_append, Nat.zero_mul, Nat.zero_add] at le ⊢
    exact .next le rfl (.stop le)
  | cons x ws ih =>
    intro na nb ne a b f e tab o K le
    rw [file_cons, List.length_cons] at le
    have rs := returnSpan x ws a b f e na nb ne ws.length tab o (K := K) le
    have ih' := ih na (nb+1) ne a (Dict.entry x ++ b) f e tab o (K := K) (by
      have h := rs.bound rs.run (Nat.le_refl _)
      simp only [cells, T.len, List.length_append, Dict.length_entry] at h ⊢
      have hle := le
      simp only [cells, T.len, List.length_append, Dict.length_entry] at hle
      omega)
    rw [file_reverse x ws b, List.length_cons, add_succ_comm nb ws.length]
    exact Span.retime (rs.append ih') (by rw [Nat.add_mul, Nat.one_mul]; omega)

/-- One recall: the top exhausted left name returns onto the left
dictionary; the next recall is due. -/
private theorem recallSpan (x : BitVec p) (ws : List (BitVec p)) (a b f : Tape) (na nb _ne np : Nat)
    (tab : List Bool) (o : Tape) {K : Nat}
    (le : cells ⟨.pop .recall, p, 0, na, nb, ws.length+1, np, 0, ⟨a, b, f, Dict.entry x ++ Dict.file ws, [], []⟩,
      [], tab, o⟩ ≤ K) :
    Span step cells K ⟨.pop .recall, p, 0, na, nb, ws.length+1, np, 0, ⟨a, b, f, Dict.entry x ++ Dict.file ws, [], []⟩,
      [], tab, o⟩ (move p)
      ⟨.pop .recall, p, 0, na+1, nb, ws.length, np, 0, ⟨Dict.entry x ++ a, b, f, Dict.file ws, [], []⟩, [], tab, o⟩ := by
  have h1 : Span step cells K ⟨.pop .recall, p, 0, na, nb, ws.length+1, np, 0,
      ⟨a, b, f, Dict.entry x ++ Dict.file ws, [], []⟩, [], tab, o⟩ (2*p+1)
      ⟨.push .recall, p, 0, na, nb, ws.length+1, np, 0, ⟨Dict.entry x ++ a, b, f, Dict.file ws, [], []⟩, [], tab, o⟩ := by
    simpa only [T.putSrc, T.putDst] using
      moveSpan .recall x (Dict.file ws) a _ ws.length na nb (ws.length+1) np 0 tab o rfl rfl rfl le
  have c1 := h1.bound h1.run (Nat.le_refl _)
  have c2 : cells ⟨.pop .recall, p, 0, na+1, nb, ws.length, np, 0, ⟨Dict.entry x ++ a, b, f, Dict.file ws, [], []⟩,
      [], tab, o⟩ ≤ K := by
    have := c1
    simp only [cells] at this ⊢
    omega
  exact Span.retime (h1.append (.next c1 rfl (.stop c2))) (by unfold move; omega)

/-- The exhausted left names, top first, return onto the left dictionary. -/
private theorem recallAux (ws : List (BitVec p)) : ∀ (na nb np : Nat) (a b f : Tape) (tab : List Bool) (o : Tape) {K : Nat},
    cells ⟨.pop .recall, p, 0, na, nb, ws.length, np, 0, ⟨a, b, f, Dict.file ws, [], []⟩, [], tab, o⟩ ≤ K →
    Span step cells K ⟨.pop .recall, p, 0, na, nb, ws.length, np, 0, ⟨a, b, f, Dict.file ws, [], []⟩, [], tab, o⟩
      (ws.length * move p)
      ⟨.pop .recall, p, 0, na + ws.length, nb, 0, np, 0, ⟨Dict.file ws.reverse ++ a, b, f, [], [], []⟩, [], tab, o⟩ := by
  induction ws with
  | nil =>
    intro na nb np a b f tab o K le
    simp only [List.length_nil, file_nil, List.reverse_nil, List.nil_append, Nat.zero_mul, Nat.add_zero] at le ⊢
    exact .stop le
  | cons x ws ih =>
    intro na nb np a b f tab o K le
    rw [file_cons, List.length_cons] at le
    have rs := recallSpan x ws a b f na nb ws.length np tab o (K := K) le
    have ih' := ih (na+1) nb np (Dict.entry x ++ a) b f tab o (K := K) (by
      have h := rs.bound rs.run (Nat.le_refl _)
      simp only [cells, T.len, List.length_append, Dict.length_entry] at h ⊢
      have hle := le
      simp only [cells, T.len, List.length_append, Dict.length_entry] at hle
      omega)
    rw [file_reverse x ws a, List.length_cons, add_succ_comm na ws.length]
    exact Span.retime (rs.append ih') (by rw [Nat.add_mul, Nat.one_mul]; omega)

theorem flat_append (p : Nat) (as bs : List (Node × Node)) : flat p (as ++ bs) = flat p as ++ flat p bs :=
  List.flatMap_append

theorem flat_bits (p : Nat) (as : List (Node × Node)) : 2 * (flat p as).length = hit p * as.length := by
  rw [flat_length, hit, ← Nat.mul_assoc]
  congr 1
  omega

/-- One row conserves storage apart from the table it reads and the arcs
it leaves: the table bits spent return as one arc per set entry. -/
private theorem row_cells (adj : Nat → Nat → Bool) (x : BitVec p) (ys : List (BitVec p)) (a f e : Tape)
    (na ne np g : Nat) (rest : List Bool) (o : Tape) :
    cells ⟨.pop .drop, p, 0, na, 0, ne, np + ys.length, g, ⟨a, [], Dict.file ys.reverse ++ f, e, Dict.entry x, []⟩, [],
        rest, flat p (outgo adj x ys).reverse ++ o⟩ + (bits adj x ys).length =
      cells ⟨.pop .take, p, 0, na, ys.length, ne, np, g, ⟨a, Dict.file ys, f, e, Dict.entry x, []⟩, [],
        bits adj x ys ++ rest, o⟩ + hit p * (bits adj x ys).count true := by
  have h1 : 2 * ((flat p (outgo adj x ys).reverse ++ o).length) =
      2 * (flat p (outgo adj x ys).reverse).length + 2 * o.length := by
    rw [List.length_append]
    omega
  have h2 : 2 * (flat p (outgo adj x ys).reverse).length = hit p * (bits adj x ys).count true := by
    rw [flat_length, List.length_reverse, outgo_length, hit, ← Nat.mul_assoc]
    congr 1
    omega
  simp only [cells, T.len, Dict.length_file, List.length_append, List.length_reverse, Dict.length_entry,
    List.length_nil]
  omega

/-! ### The whole pass -/

/-- Every left name gets its row and is parked on the exhausted tape. -/
private theorem outerAux (adj : Nat → Nat → Bool) (ys : List (BitVec p)) (xs : List (BitVec p)) :
    ∀ (e : Tape) (ne : Nat) (o : Tape) {K : Nat},
    cells ⟨.pop .load, p, 0, xs.length, ys.length, ne, 0, 0, ⟨Dict.file xs, Dict.file ys, [], e, [], []⟩, [],
      grid adj xs ys, o⟩ + hit p * (grid adj xs ys).count true ≤ K →
    Span step cells K
      ⟨.pop .load, p, 0, xs.length, ys.length, ne, 0, 0, ⟨Dict.file xs, Dict.file ys, [], e, [], []⟩, [],
        grid adj xs ys, o⟩
      (xs.length * row p ys.length + hit p * (grid adj xs ys).count true)
      ⟨.pop .load, p, 0, 0, ys.length, ne + xs.length, 0, 0, ⟨[], Dict.file ys, [], Dict.file xs.reverse ++ e, [], []⟩,
        [], [], flat p (arcs adj xs ys).reverse ++ o⟩ := by
  induction xs with
  | nil =>
    intro e ne o K le
    simp only [List.length_nil, file_nil, List.reverse_nil, List.nil_append, arcs, List.flatMap_nil, flat,
      grid, Nat.zero_mul, Nat.zero_add, List.count_nil] at le ⊢
    exact .stop (by omega)
  | cons x xs ih =>
    intro e ne o K le
    have hlen : (arcs adj (x :: xs) ys).length = (outgo adj x ys).length + (arcs adj xs ys).length := by
      rw [arcs_cons, List.length_append]
    rw [grid_cons, List.count_append, Nat.mul_add, file_cons, List.length_cons] at le
    -- the load
    have cload : cells ⟨.pop .load, p, 0, xs.length+1, ys.length, ne, 0, 0,
        ⟨Dict.entry x ++ Dict.file xs, Dict.file ys, [], e, [], []⟩, [], bits adj x ys ++ grid adj xs ys, o⟩ ≤ K := by
      have := le
      simp only [cells, T.len, List.length_append, Dict.length_entry] at this ⊢
      omega
    have ld : Span step cells K ⟨.pop .load, p, 0, xs.length+1, ys.length, ne, 0, 0,
        ⟨Dict.entry x ++ Dict.file xs, Dict.file ys, [], e, [], []⟩, [], bits adj x ys ++ grid adj xs ys, o⟩ (move p)
        ⟨.pop .take, p, 0, xs.length, ys.length, ne, 0, 1,
          ⟨Dict.file xs, Dict.file ys, [], e, Dict.entry x, []⟩, [], bits adj x ys ++ grid adj xs ys, o⟩ := by
      have h1 : Span step cells K ⟨.pop .load, p, 0, xs.length+1, ys.length, ne, 0, 0,
          ⟨Dict.entry x ++ Dict.file xs, Dict.file ys, [], e, [], []⟩, [], bits adj x ys ++ grid adj xs ys, o⟩ (2*p+1)
          ⟨.push .load, p, 0, xs.length+1, ys.length, ne, 0, 0,
            ⟨Dict.file xs, Dict.file ys, [], e, Dict.entry x, []⟩, [], bits adj x ys ++ grid adj xs ys, o⟩ := by
        simpa only [T.putSrc, T.putDst, List.append_nil] using
          moveSpan .load x (Dict.file xs) [] _ xs.length (xs.length+1) ys.length ne 0 0 _ o rfl rfl rfl cload
      have c1 := h1.bound h1.run (Nat.le_refl _)
      have c2 : cells ⟨.pop .take, p, 0, xs.length, ys.length, ne, 0, 0 + 1,
          ⟨Dict.file xs, Dict.file ys, [], e, Dict.entry x, []⟩, [], bits adj x ys ++ grid adj xs ys, o⟩ ≤ K := by
        have := c1
        simp only [cells] at this ⊢
        omega
      exact Span.retime (h1.append (.next c1 rfl (.stop c2))) (by unfold move; omega)
    -- the row
    have crow : cells ⟨.pop .take, p, 0, xs.length, ys.length, ne, 0, 1,
        ⟨Dict.file xs, Dict.file ys, [], e, Dict.entry x, []⟩, [], bits adj x ys ++ grid adj xs ys, o⟩ +
        hit p * (bits adj x ys).count true ≤ K := by
      have hle := le
      have h := cload
      simp only [cells, T.len, List.length_append, Dict.length_entry, List.length_nil] at hle h ⊢
      omega
    have rw' := rowAux adj x ys (Dict.file xs) [] e xs.length ne 0 1 (grid adj xs ys) o crow
    rw [Nat.zero_add] at rw'
    -- the drop
    have cdrop : cells ⟨.pop .drop, p, 0, xs.length, 0, ne, ys.length, 1,
        ⟨Dict.file xs, [], Dict.file ys.reverse ++ [], e, Dict.entry x, []⟩, [], grid adj xs ys,
        flat p (outgo adj x ys).reverse ++ o⟩ ≤ K := (rw'.bound rw'.run (Nat.le_refl _))
    have dr : Span step cells K ⟨.pop .drop, p, 0, xs.length, 0, ne, ys.length, 1,
        ⟨Dict.file xs, [], Dict.file ys.reverse ++ [], e, Dict.entry x, []⟩, [], grid adj xs ys,
        flat p (outgo adj x ys).reverse ++ o⟩ (move p)
        ⟨.pop .return, p, 0, xs.length, 0, ne+1, ys.length, 0,
          ⟨Dict.file xs, [], Dict.file ys.reverse, Dict.entry x ++ e, [], []⟩, [], grid adj xs ys,
          flat p (outgo adj x ys).reverse ++ o⟩ := by
      have h1 : Span step cells K ⟨.pop .drop, p, 0, xs.length, 0, ne, ys.length, 1,
          ⟨Dict.file xs, [], Dict.file ys.reverse ++ [], e, Dict.entry x, []⟩, [], grid adj xs ys,
          flat p (outgo adj x ys).reverse ++ o⟩ (2*p+1)
          ⟨.push .drop, p, 0, xs.length, 0, ne, ys.length, 1,
            ⟨Dict.file xs, [], Dict.file ys.reverse, Dict.entry x ++ e, [], []⟩, [], grid adj xs ys,
            flat p (outgo adj x ys).reverse ++ o⟩ := by
        simpa only [T.putSrc, T.putDst, List.append_nil] using
          moveSpan .drop x [] e _ 0 xs.length 0 ne ys.length 1 _ _ (by simp only [T.src, List.append_nil]) rfl rfl cdrop
      have c1 := h1.bound h1.run (Nat.le_refl _)
      have c2 : cells ⟨.pop .return, p, 0, xs.length, 0, ne+1, ys.length, 0,
          ⟨Dict.file xs, [], Dict.file ys.reverse, Dict.entry x ++ e, [], []⟩, [], grid adj xs ys,
          flat p (outgo adj x ys).reverse ++ o⟩ ≤ K := by
        have := c1
        simp only [cells] at this ⊢
        omega
      exact Span.retime (h1.append (.next c1 rfl (.stop c2))) (by unfold move; omega)
    -- the returns
    have cret : cells ⟨.pop .return, p, 0, xs.length, 0, ne+1, ys.length, 0,
        ⟨Dict.file xs, [], Dict.file ys.reverse, Dict.entry x ++ e, [], []⟩, [], grid adj xs ys,
        flat p (outgo adj x ys).reverse ++ o⟩ ≤ K := dr.bound dr.run (Nat.le_refl _)
    have rl := returnAux ys.reverse xs.length 0 (ne+1) (Dict.file xs) [] []
      (Dict.entry x ++ e) (grid adj xs ys) (flat p (outgo adj x ys).reverse ++ o) (K := K) (by
      simpa only [List.length_reverse, List.append_nil, Nat.zero_add] using cret)
    rw [List.length_reverse, List.reverse_reverse, List.append_nil, List.append_nil, Nat.zero_add] at rl
    -- the rest
    have eq1 : cells ⟨.pop .take, p, 0, xs.length, ys.length, ne, 0, 1,
        ⟨Dict.file xs, Dict.file ys, [], e, Dict.entry x, []⟩, [], bits adj x ys ++ grid adj xs ys, o⟩ =
        cells ⟨.pop .load, p, 0, xs.length+1, ys.length, ne, 0, 0,
          ⟨Dict.entry x ++ Dict.file xs, Dict.file ys, [], e, [], []⟩, [], bits adj x ys ++ grid adj xs ys, o⟩ := by
      simp only [cells, T.len, List.length_append, Dict.length_entry, List.length_nil]
      omega
    have rc := row_cells adj x ys (Dict.file xs) [] e xs.length ne 0 1 (grid adj xs ys) o
    rw [Nat.zero_add] at rc
    have eq2 : cells ⟨.pop .return, p, 0, xs.length, 0, ne+1, ys.length, 0,
        ⟨Dict.file xs, [], Dict.file ys.reverse, Dict.entry x ++ e, [], []⟩, [], grid adj xs ys,
        flat p (outgo adj x ys).reverse ++ o⟩ =
        cells ⟨.pop .drop, p, 0, xs.length, 0, ne, ys.length, 1,
          ⟨Dict.file xs, [], Dict.file ys.reverse ++ [], e, Dict.entry x, []⟩, [], grid adj xs ys,
          flat p (outgo adj x ys).reverse ++ o⟩ := by
      simp only [cells, T.len, List.length_append, Dict.length_entry]
      omega
    have eq3 : cells ⟨.pop .load, p, 0, xs.length, ys.length, ne+1, 0, 0,
        ⟨Dict.file xs, Dict.file ys, [], Dict.entry x ++ e, [], []⟩, [], grid adj xs ys,
        flat p (outgo adj x ys).reverse ++ o⟩ =
        cells ⟨.pop .return, p, 0, xs.length, 0, ne+1, ys.length, 0,
          ⟨Dict.file xs, [], Dict.file ys.reverse, Dict.entry x ++ e, [], []⟩, [], grid adj xs ys,
          flat p (outgo adj x ys).reverse ++ o⟩ := by
      simp only [cells, T.len, List.length_append, Dict.length_file, List.length_reverse, Dict.length_entry]
      omega
    have step1 : cells ⟨.pop .load, p, 0, xs.length, ys.length, ne+1, 0, 0,
        ⟨Dict.file xs, Dict.file ys, [], Dict.entry x ++ e, [], []⟩, [], grid adj xs ys,
        flat p (outgo adj x ys).reverse ++ o⟩ + hit p * (grid adj xs ys).count true =
        cells ⟨.pop .drop, p, 0, xs.length, 0, ne, ys.length, 1,
          ⟨Dict.file xs, [], Dict.file ys.reverse ++ [], e, Dict.entry x, []⟩, [], grid adj xs ys,
          flat p (outgo adj x ys).reverse ++ o⟩ + hit p * (grid adj xs ys).count true := by
      rw [eq3, eq2]
    have step2 : cells ⟨.pop .drop, p, 0, xs.length, 0, ne, ys.length, 1,
          ⟨Dict.file xs, [], Dict.file ys.reverse ++ [], e, Dict.entry x, []⟩, [], grid adj xs ys,
          flat p (outgo adj x ys).reverse ++ o⟩ + hit p * (grid adj xs ys).count true ≤
        cells ⟨.pop .drop, p, 0, xs.length, 0, ne, ys.length, 1,
          ⟨Dict.file xs, [], Dict.file ys.reverse ++ [], e, Dict.entry x, []⟩, [], grid adj xs ys,
          flat p (outgo adj x ys).reverse ++ o⟩ + (bits adj x ys).length +
          hit p * (grid adj xs ys).count true := by
      omega
    have step3 : cells ⟨.pop .drop, p, 0, xs.length, 0, ne, ys.length, 1,
          ⟨Dict.file xs, [], Dict.file ys.reverse ++ [], e, Dict.entry x, []⟩, [], grid adj xs ys,
          flat p (outgo adj x ys).reverse ++ o⟩ + (bits adj x ys).length +
          hit p * (grid adj xs ys).count true =
        cells ⟨.pop .take, p, 0, xs.length, ys.length, ne, 0, 1,
          ⟨Dict.file xs, Dict.file ys, [], e, Dict.entry x, []⟩, [], bits adj x ys ++ grid adj xs ys, o⟩ +
          (hit p * (bits adj x ys).count true + hit p * (grid adj xs ys).count true) := by
      rw [rc]
      omega
    have step4 : cells ⟨.pop .take, p, 0, xs.length, ys.length, ne, 0, 1,
          ⟨Dict.file xs, Dict.file ys, [], e, Dict.entry x, []⟩, [], bits adj x ys ++ grid adj xs ys, o⟩ +
          (hit p * (bits adj x ys).count true + hit p * (grid adj xs ys).count true) =
        cells ⟨.pop .load, p, 0, xs.length+1, ys.length, ne, 0, 0,
          ⟨Dict.entry x ++ Dict.file xs, Dict.file ys, [], e, [], []⟩, [], bits adj x ys ++ grid adj xs ys, o⟩ +
          (hit p * (bits adj x ys).count true + hit p * (grid adj xs ys).count true) := by
      rw [eq1]
    have ih' := ih (Dict.entry x ++ e) (ne+1) (flat p (outgo adj x ys).reverse ++ o) (K := K)
      (Nat.le_trans (Nat.le_trans (Nat.le_of_eq step1) step2)
        (Nat.le_trans (Nat.le_of_eq step3) (Nat.le_trans (Nat.le_of_eq step4) le)))
    have hout : flat p (arcs adj (x :: xs) ys).reverse ++ o =
        flat p (arcs adj xs ys).reverse ++ (flat p (outgo adj x ys).reverse ++ o) := by
      rw [arcs_cons, List.reverse_append, flat_append, ← List.append_assoc]
    have hend : Dict.file (x :: xs).reverse ++ e = Dict.file xs.reverse ++ (Dict.entry x ++ e) :=
      file_reverse x xs e
    rw [hout, hend, List.length_cons, add_succ_comm ne xs.length, grid_cons, List.count_append]
    exact Span.retime (((ld.append rw').append dr).append (rl.append ih')) (by
      unfold row
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add xs.length _ _, Nat.mul_add ys.length (pair p) (move p),
        Nat.mul_add (hit p) _ _]
      omega)


/-- The links pass: every left name gets its row, the left dictionary is
recalled and the pass halts. The start plus one arc per set entry bounds
the storage at every step. -/
theorem pass (adj : Nat → Nat → Bool) (xs ys : List (BitVec p)) :
    Span step cells (space p xs.length ys.length (grid adj xs ys))
      (start p xs ys (grid adj xs ys))
      (time p xs.length ys.length (arcs adj xs ys).length)
      (finish p xs ys (flat p (arcs adj xs ys).reverse)) := by
  have hlen := arcs_length adj xs ys
  rw [hlen]
  have le : cells (start p xs ys (grid adj xs ys)) + hit p * (grid adj xs ys).count true ≤
      space p xs.length ys.length (grid adj xs ys) := by
    rw [start_cells]
    simp only [space]
    omega
  have o : Span step cells (space p xs.length ys.length (grid adj xs ys))
      ⟨.pop .load, p, 0, xs.length, ys.length, 0, 0, 0, ⟨Dict.file xs, Dict.file ys, [], [], [], []⟩, [],
        grid adj xs ys, []⟩
      (xs.length * row p ys.length + hit p * (grid adj xs ys).count true)
      ⟨.pop .load, p, 0, 0, ys.length, xs.length, 0, 0, ⟨[], Dict.file ys, [], Dict.file xs.reverse, [], []⟩,
        [], [], flat p (arcs adj xs ys).reverse⟩ := by
    have h := outerAux adj ys xs [] 0 [] le
    simp only [Nat.zero_add, List.append_nil] at h
    exact h
  have co := o.bound o.run (Nat.le_refl _)
  have e1 : step ⟨.pop .load, p, 0, 0, ys.length, xs.length, 0, 0,
        ⟨[], Dict.file ys, [], Dict.file xs.reverse, [], []⟩, [], [], flat p (arcs adj xs ys).reverse⟩ =
      some ⟨.pop .recall, p, 0, 0, ys.length, xs.length, 0, 0,
        ⟨[], Dict.file ys, [], Dict.file xs.reverse, [], []⟩, [], [], flat p (arcs adj xs ys).reverse⟩ := rfl
  have cr : cells ⟨.pop .recall, p, 0, 0, ys.length, xs.length, 0, 0,
      ⟨[], Dict.file ys, [], Dict.file xs.reverse, [], []⟩, [], [], flat p (arcs adj xs ys).reverse⟩ ≤
      space p xs.length ys.length (grid adj xs ys) := co
  have r : Span step cells (space p xs.length ys.length (grid adj xs ys))
      ⟨.pop .recall, p, 0, 0, ys.length, xs.length, 0, 0,
        ⟨[], Dict.file ys, [], Dict.file xs.reverse, [], []⟩, [], [], flat p (arcs adj xs ys).reverse⟩
      (xs.length * move p)
      ⟨.pop .recall, p, 0, xs.length, ys.length, 0, 0, 0,
        ⟨Dict.file xs, Dict.file ys, [], [], [], []⟩, [], [], flat p (arcs adj xs ys).reverse⟩ := by
    have h := recallAux xs.reverse 0 ys.length 0 [] (Dict.file ys) [] [] (flat p (arcs adj xs ys).reverse) (K := space p xs.length ys.length (grid adj xs ys)) (by
      simpa only [List.length_reverse, List.reverse_reverse] using cr)
    simpa only [List.length_reverse, List.reverse_reverse, List.append_nil, Nat.zero_add] using h
  have rr := r.bound r.run (Nat.le_refl _)
  have e2 : step ⟨.pop .recall, p, 0, xs.length, ys.length, 0, 0, 0,
        ⟨Dict.file xs, Dict.file ys, [], [], [], []⟩, [], [], flat p (arcs adj xs ys).reverse⟩ =
      some (finish p xs ys (flat p (arcs adj xs ys).reverse)) := rfl
  exact Span.retime ((o.append (.next co e1 r)).append (.next rr e2 (.stop rr))) (by
    unfold time
    omega)

/-- The exact run. -/
theorem call (adj : Nat → Nat → Bool) (xs ys : List (BitVec p)) :
    Run step (start p xs ys (grid adj xs ys)) (time p xs.length ys.length (arcs adj xs ys).length)
      (finish p xs ys (flat p (arcs adj xs ys).reverse)) :=
  (pass adj xs ys).run

def eval : Nat → State → State
  | 0, s => s
  | k+1, s => eval k ((step s).getD s)

theorem eval_exact {s t : State} {n : Nat} (r : Run step s n t) : eval n s = t := by
  induction r with
  | nil => rfl
  | next e _ ih => rw [eval, e]; exact ih

/-- The output stack holds the arcs of the table with the latest on top,
and the table is spent. -/
theorem out_eq (adj : Nat → Nat → Bool) (xs ys : List (BitVec p)) :
    (eval (time p xs.length ys.length (arcs adj xs ys).length) (start p xs ys (grid adj xs ys))).out =
      flat p (arcs adj xs ys).reverse := by
  rw [eval_exact (call adj xs ys)]
  rfl

/-- On the symmetrized table of a packet the pass produces the arcs of the
packet's closure: the list that `links` keeps for the ordered pairs. -/
theorem packet_pass (es : List (Row p w)) (xs ys : List (BitVec p)) :
    Span step cells (space p xs.length ys.length (sym es xs ys))
      (start p xs ys (sym es xs ys))
      (time p xs.length ys.length (arcs (Build.graph names es) xs ys).length)
      (finish p xs ys (flat p (arcs (Build.graph names es) xs ys).reverse)) := by
  rw [sym_table]
  exact pass (Build.graph names es) xs ys

theorem packet_call (es : List (Row p w)) (xs ys : List (BitVec p)) :
    Run step (start p xs ys (sym es xs ys)) (time p xs.length ys.length (arcs (Build.graph names es) xs ys).length)
      (finish p xs ys (flat p (arcs (Build.graph names es) xs ys).reverse)) :=
  (packet_pass es xs ys).run

theorem packet_out (es : List (Row p w)) (xs ys : List (BitVec p)) :
    (eval (time p xs.length ys.length (arcs (Build.graph names es) xs ys).length)
      (start p xs ys (sym es xs ys))).out = flat p (arcs (Build.graph names es) xs ys).reverse := by
  rw [eval_exact (packet_call es xs ys)]
  rfl

/-- With one dictionary paired with itself the arcs are `links` in the
order the search visits the pairs, and the output is that list with the
latest arc on top. -/
theorem links_out (es : List (Row p w)) (xs : List (BitVec p)) :
    (eval (time p xs.length xs.length (links (Build.graph names es) (xs.map BitVec.toNat)).length)
      (start p xs xs (sym es xs xs))).out =
      flat p (links (Build.graph names es) (xs.map BitVec.toNat)).reverse := by
  rw [← arcs_links (Build.graph names es) xs]
  exact packet_out es xs xs

/-- Among lists whose node names fit, the output identifies the entire
ordered link list, including repeated occurrences. -/
theorem links_unique (es : List (Row p w)) (xs : List (BitVec p)) (as : List (Node × Node))
    (fits : ∀ e ∈ as, num e.1 < 2^p ∧ num e.2 < 2^p) :
    (eval (time p xs.length xs.length (links (Build.graph names es) (xs.map BitVec.toNat)).length)
      (start p xs xs (sym es xs xs))).out = flat p as.reverse ↔
      links (Build.graph names es) (xs.map BitVec.toNat) = as := by
  rw [links_out, ← arcs_links (Build.graph names es) xs]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have rev := flat_injective
    (fun e he => arcs_fit (Build.graph names es) xs xs e (List.mem_reverse.mp he))
    (fun e he => fits e (List.mem_reverse.mp he)) h
  simpa only [List.reverse_reverse] using congrArg List.reverse rev

/-- A source shorter than its count stalls in the move. -/
theorem stall (c k na nb ne np g : Nat) (b f e l r v : Tape) (tab : List Bool) (o : Tape) :
    step ⟨.pop .load, c+1, k, na+1, nb, ne, np, g, ⟨[], b, f, e, l, r⟩, v, tab, o⟩ = none := rfl

/-- A register shorter than the width stalls in the copy. -/
theorem copy_stall (sd : Side) (c k na nb ne np g : Nat) (t : T) (tab : List Bool) (o : Tape)
    (hreg : T.reg sd t = []) :
    step ⟨.cpop sd, c+1, k, na, nb, ne, np, g, t, [], tab, o⟩ = none := by
  cases sd <;> simp only [T.reg] at hreg <;> simp only [step, T.reg, hreg]

/-- A table shorter than the pairs stalls in the read. -/
theorem read_stall (c k na nb ne np g : Nat) (t : T) (v : Tape) (o : Tape) :
    step ⟨.read, c, k, na, nb, ne, np, g, t, v, [], o⟩ = none := rfl

end URMBitRun.Graph.Links

#print axioms URMBitRun.Graph.Links.step
#print axioms URMBitRun.Graph.Links.cells
#print axioms URMBitRun.Graph.Links.halt
#print axioms URMBitRun.Graph.Links.tag_cells
#print axioms URMBitRun.Graph.Links.copy_cells
#print axioms URMBitRun.Graph.Links.pair_miss_cells
#print axioms URMBitRun.Graph.Links.pair_hit_cells
#print axioms URMBitRun.Graph.Links.flat_reverse_cons
#print axioms URMBitRun.Graph.Links.flat_append
#print axioms URMBitRun.Graph.Links.flat_bits
#print axioms URMBitRun.Graph.Links.node_injective
#print axioms URMBitRun.Graph.Links.flat_injective
#print axioms URMBitRun.Graph.Links.arcs_links
#print axioms URMBitRun.Graph.Links.arcs_fit
#print axioms URMBitRun.Graph.Links.outgo_length
#print axioms URMBitRun.Graph.Links.grid_length
#print axioms URMBitRun.Graph.Links.arcs_length
#print axioms URMBitRun.Graph.Links.flat_length
#print axioms URMBitRun.Graph.Links.join_append
#print axioms URMBitRun.Graph.Links.join_map
#print axioms URMBitRun.Graph.Links.sym_cons
#print axioms URMBitRun.Graph.Links.sym_table
#print axioms URMBitRun.Graph.Links.start_cells
#print axioms URMBitRun.Graph.Links.pass
#print axioms URMBitRun.Graph.Links.call
#print axioms URMBitRun.Graph.Links.eval_exact
#print axioms URMBitRun.Graph.Links.out_eq
#print axioms URMBitRun.Graph.Links.packet_pass
#print axioms URMBitRun.Graph.Links.packet_call
#print axioms URMBitRun.Graph.Links.packet_out
#print axioms URMBitRun.Graph.Links.links_out
#print axioms URMBitRun.Graph.Links.links_unique
#print axioms URMBitRun.Graph.Links.stall
#print axioms URMBitRun.Graph.Links.copy_stall
#print axioms URMBitRun.Graph.Links.read_stall
