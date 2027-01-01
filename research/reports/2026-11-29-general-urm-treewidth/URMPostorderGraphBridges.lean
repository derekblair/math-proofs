import URMPostorderGraphCopies

/-!
Complete the two stacks above the links. One flag per name routes a
bridge to the protected or free stack. For the two terminal lists an
all-true unary count suffices. A clock delimits one dictionary name,
even at width zero. Turn it onto two tapes, zeroing the copy for a
source or sink. Emit the head of the arc first, then its tail. The
two outputs can go straight to the parallel copy pass.
-/
set_option autoImplicit false

namespace URMBitRun.Graph.Bridges
open Trial URMSeparator VertexCut
open Links (Tape flat)
variable {p w : Nat}

inductive Kind where
  | inlet | outlet | through
  deriving DecidableEq, Repr

def edge : Kind → Nat → Copies.Edge
  | .inlet, x => (.source, .input x)
  | .outlet, x => (.output x, .sink)
  | .through, x => bridge x

/-- First tag bit indicates a named node. The second distinguishes
input from output and source from sink. -/
def leftNamed : Kind → Bool
  | .inlet => false
  | _ => true

def rightNamed : Kind → Bool
  | .outlet => false
  | _ => true

def mask (keep : Bool) (z : Bool × Bool) := if keep then z else (false,false)

def words (k : Kind) (v : Tape) : Tape :=
  (Dict.copy (leftNamed k) :: Dict.copy (!rightNamed k) :: v.map (mask (leftNamed k))) ++
  (Dict.copy (rightNamed k) :: Dict.copy (leftNamed k) :: v.map (mask (rightNamed k)))

private theorem zero_name (x : BitVec p) :
    (Dict.entry x).map (mask false) = Dict.entry (BitVec.ofNat p 0) := by
  apply List.ext_getElem
  · simp [Dict.length_entry]
  · intro i h g
    simp [Dict.entry,word,mask,Dict.copy]

theorem words_eq (k : Kind) (x : BitVec p) :
    words k (Dict.entry x) = Copies.block p (edge k x.toNat) := by
  have yes : (Dict.entry x).map (mask true) = Dict.entry x := List.map_id _
  cases k <;>
    simp only [words, leftNamed, rightNamed, yes, zero_name, Copies.block,
      edge, bridge, Links.node, Links.tag, Links.name, Links.num, Links.ofNat_eq] <;> rfl

abbrev Bank := Tape × Tape

def emit (b : Bool) (w : Tape) (o : Bank) : Bank :=
  if b then (w ++ o.1, o.2) else (o.1, w ++ o.2)

private theorem emit_append (b : Bool) (u v : Tape) (o : Bank) :
    emit b (u ++ v) o = emit b u (emit b v o) := by
  cases b <;> simp [emit]

private theorem emit_nil (b : Bool) (o : Bank) : emit b [] o = o := by
  cases b <;> rfl

private theorem emit_cons (b : Bool) (z : Bool × Bool) (v : Tape) (o : Bank) :
    emit b (z :: v) o = emit b [z] (emit b v o) :=
  emit_append b [z] v o

inductive Mode where
  | check | turn (b : Bool) | right (b : Bool) | rightTag (b : Bool)
  | left (b : Bool) | leftTag (b : Bool) | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  clock : Nat
  flags : List Bool
  src : Tape
  lo : Tape
  hi : Tape
  out : Bank
  deriving DecidableEq, Repr

def start (p : Nat) (flags : List Bool) (src : Tape) (o : Bank) : State :=
  ⟨.check,p,flags,src,[],[],o⟩

def finish (p : Nat) (o : Bank) : State :=
  ⟨.done,p,[],[],[],[],o⟩

def step (k : Kind) (s : State) : Option State :=
  match s.pc with
  | .check => match s.flags with
    | [] => match s.src with
      | [] => some {s with pc := .done}
      | _::_ => none
    | b::bs => some {s with pc := .turn b, flags := bs}
  | .turn b => match s.clock with
    | 0 => some {s with pc := .right b}
    | c+1 => match s.src with
      | [] => none
      | z::zs => some {s with
          clock := c, src := zs
          lo := mask (leftNamed k) z :: s.lo, hi := mask (rightNamed k) z :: s.hi}
  | .right b => match s.hi with
    | z::zs => some {s with hi := zs, clock := s.clock+1, out := emit b [z] s.out}
    | [] => some {s with pc := .rightTag b, out := emit b [Dict.copy (leftNamed k)] s.out}
  | .rightTag b => some {s with pc := .left b, out := emit b [Dict.copy (rightNamed k)] s.out}
  | .left b => match s.lo with
    | z::zs => some {s with lo := zs, out := emit b [z] s.out}
    | [] => some {s with pc := .leftTag b, out := emit b [Dict.copy (!rightNamed k)] s.out}
  | .leftTag b => some {s with pc := .check, out := emit b [Dict.copy (leftNamed k)] s.out}
  | .done => none

theorem halt (k : Kind) (p : Nat) (o : Bank) : step k (finish p o) = none := rfl

theorem short (k : Kind) (b : Bool) (c : Nat) (bs : List Bool) (l h : Tape) (o : Bank) :
    step k ⟨.turn b,c+1,bs,[],l,h,o⟩ = none := rfl

def size (o : Bank) := o.1.length + o.2.length

/-- Four bits for the twelve modes (including the routing flag), two for the kind. -/
def cells (s : State) :=
  s.clock + s.flags.length + 2*(s.src.length + s.lo.length + s.hi.length + size s.out) + 6

/-- Retain a credit for the popped flag until the last tag cell is pushed. -/
def credit (s : State) := cells s + match s.pc with
  | .check | .done => 0
  | _ => 1

private theorem size_emit (b : Bool) (z : Bool × Bool) (o : Bank) :
    size (emit b [z] o) = size o + 1 := by
  cases b <;> simp [size, emit] <;> omega

theorem monotone (k : Kind) (s t : State) (e : step k s = some t) : credit s ≤ credit t := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq, reduceCtorEq] at e
  all_goals first | contradiction |
    (subst t; simp only [credit, cells, *, List.length_cons, size_emit] <;> omega)

private theorem bounded {k : Kind} {s t : State} {n : Nat} (h : Run (step k) s n t) :
    Span (step k) cells (credit t) s n t ∧ credit s ≤ credit t := by
  induction h with
  | nil => exact ⟨.stop (Nat.le_add_right _ _), Nat.le_refl _⟩
  | next e _ ih =>
    have le := Nat.le_trans (monotone _ _ _ e) ih.2
    exact ⟨.next (Nat.le_trans (Nat.le_add_right _ _) le) e ih.1, le⟩

private theorem retime {k : Kind} {s t : State} {n m : Nat}
    (h : Run (step k) s n t) (e : n = m) : Run (step k) s m t := e ▸ h

/-! ### A single name -/

private theorem turn (k : Kind) (b : Bool) (bs : List Bool) (v i l h : Tape) (o : Bank) :
    Run (step k) ⟨.turn b,v.length,bs,v ++ i,l,h,o⟩ (v.length+1)
      ⟨.right b,0,bs,i,(v.map (mask (leftNamed k))).reverse ++ l,
       (v.map (mask (rightNamed k))).reverse ++ h,o⟩ := by
  induction v generalizing l h with
  | nil => exact .one rfl
  | cons z v ih =>
    simp only [List.map_cons, List.length_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact .next rfl (ih _ _)

private theorem right (k : Kind) (b : Bool) (bs : List Bool) (i l h : Tape) (o : Bank) (c : Nat) :
    Run (step k) ⟨.right b,c,bs,i,l,h,o⟩ (h.length+2)
      ⟨.left b,c+h.length,bs,i,l,[],
        emit b (Dict.copy (rightNamed k) :: Dict.copy (leftNamed k) :: h.reverse) o⟩ := by
  induction h generalizing c o with
  | nil =>
    rw [emit_cons, emit_cons b (Dict.copy (leftNamed k)), List.reverse_nil, emit_nil]
    exact .next rfl (.one rfl)
  | cons z h ih =>
    have t := ih (emit b [z] o) (c+1)
    rw [List.length_cons, List.reverse_cons, show c + (h.length+1) = c+1+h.length by omega]
    rw [← emit_append] at t
    exact .next rfl t

private theorem left (k : Kind) (b : Bool) (bs : List Bool) (i l : Tape) (o : Bank) (c : Nat) :
    Run (step k) ⟨.left b,c,bs,i,l,[],o⟩ (l.length+2)
      (start c bs i (emit b (Dict.copy (leftNamed k) :: Dict.copy (!rightNamed k) :: l.reverse) o)) := by
  induction l generalizing o with
  | nil =>
    rw [emit_cons, emit_cons b (Dict.copy (!rightNamed k)), List.reverse_nil, emit_nil]
    exact .next rfl (.one rfl)
  | cons z l ih =>
    have t := ih (emit b [z] o)
    rw [List.length_cons, List.reverse_cons]
    rw [← emit_append] at t
    exact .next rfl t

private theorem one (k : Kind) (b : Bool) (bs : List Bool) (v i : Tape) (o : Bank) :
    Run (step k) (start v.length (b::bs) (v ++ i) o) (3*v.length+6)
      (start v.length bs i (emit b (words k v) o)) := by
  have a := turn k b bs v i [] [] o
  rw [List.append_nil, List.append_nil] at a
  have d := right k b bs i (v.map (mask (leftNamed k))).reverse
    (v.map (mask (rightNamed k))).reverse o 0
  rw [List.length_reverse, List.length_map, Nat.zero_add, List.reverse_reverse] at d
  have e := left k b bs i (v.map (mask (leftNamed k))).reverse
    (emit b (Dict.copy (rightNamed k) :: Dict.copy (leftNamed k) :: v.map (mask (rightNamed k))) o)
    v.length
  rw [List.length_reverse, List.length_map, List.reverse_reverse] at e
  rw [words, emit_append]
  exact retime (.next rfl ((a.append d).append e)) (by omega)

/-! ### A whole dictionary -/

def result (k : Kind) (f : Nat → Bool) (xs : List (BitVec p)) (o : Bank) : Bank :=
  let ns := xs.map BitVec.toNat
  (flat p ((ns.filter f).map (edge k)).reverse ++ o.1,
   flat p ((ns.filter fun x => !f x).map (edge k)).reverse ++ o.2)

private theorem flat_nil (p : Nat) : flat p [] = [] := rfl

private theorem result_cons (k : Kind) (f : Nat → Bool) (x : BitVec p) (xs : List (BitVec p))
    (o : Bank) :
    result k f (x::xs) o =
      result k f xs (emit (f x.toNat) (Copies.block p (edge k x.toNat)) o) := by
  cases h : f x.toNat <;>
    simp [result, h, Links.flat_append, Links.flat_cons, flat_nil, emit, Copies.block]

def time (p n : Nat) := n*(3*p+6)+1

def space (p n s : Nat) := p+2*(n*Copies.width p+s)+6

theorem call (k : Kind) (f : Nat → Bool) (xs : List (BitVec p)) (o : Bank) :
    Run (step k) (start p ((xs.map BitVec.toNat).map f) (Dict.file xs) o)
      (time p xs.length) (finish p (result k f xs o)) := by
  induction xs generalizing o with
  | nil =>
    rw [List.length_nil, time, Nat.zero_mul]
    exact .one rfl
  | cons x xs ih =>
    have a := one k (f x.toNat) ((xs.map BitVec.toNat).map f) (Dict.entry x) (Dict.file xs) o
    rw [Dict.length_entry, words_eq] at a
    rw [result_cons, List.length_cons, List.map_cons, List.map_cons]
    exact retime (a.append (ih _)) (by unfold time; rw [Nat.succ_mul xs.length]; omega)

theorem result_size (k : Kind) (f : Nat → Bool) (xs : List (BitVec p)) (o : Bank) :
    size (result k f xs o) = xs.length*Copies.width p + size o := by
  induction xs generalizing o with
  | nil => rw [List.length_nil, Nat.zero_mul, Nat.zero_add]; rfl
  | cons x xs ih =>
    have eq : size (emit (f x.toNat) (Copies.block p (edge k x.toNat)) o) =
        Copies.width p + size o := by
      cases f x.toNat <;> simp [size, emit, Copies.block_length] <;> omega
    rw [result_cons, ih, eq, List.length_cons, Nat.succ_mul]
    omega

theorem peak (k : Kind) (f : Nat → Bool) (xs : List (BitVec p)) (o : Bank) :
    cells (finish p (result k f xs o)) = space p xs.length (size o) := by
  simp [cells, finish, result_size, space]

theorem pass (k : Kind) (f : Nat → Bool) (xs : List (BitVec p)) (o : Bank) :
    Span (step k) cells (space p xs.length (size o))
      (start p ((xs.map BitVec.toNat).map f) (Dict.file xs) o)
      (time p xs.length) (finish p (result k f xs o)) := by
  rw [← peak k f]
  exact (bounded (call k f xs o)).1

def eval (k : Kind) : Nat → State → State
  | 0, s => s
  | n+1, s => eval k n ((step k s).getD s)

theorem eval_exact {k : Kind} {n : Nat} {s t : State} (h : Run (step k) s n t) :
    eval k n s = t := by
  induction h with
  | nil => rfl
  | next e _ ih => rw [eval, e]; exact ih

/-- Observe the two stacks after the proved number of steps. -/
def output (k : Kind) (p : Nat) (bs : List Bool) (i : Tape) (o : Bank) :=
  (eval k (time p bs.length) (start p bs i o)).out

theorem output_eq (k : Kind) (f : Nat → Bool) (xs : List (BitVec p)) (o : Bank) :
    output k p ((xs.map BitVec.toNat).map f) (Dict.file xs) o = result k f xs o := by
  rw [output, List.length_map, List.length_map, eval_exact (call k f xs o)]
  rfl

/-! ### Prepare all arcs except the adjacency links -/

private theorem terminals (k : Kind) (xs : List (BitVec p)) (o : Bank) :
    output k p (List.replicate xs.length true) (Dict.file xs) o =
      (flat p ((xs.map BitVec.toNat).map (edge k)).reverse ++ o.1, o.2) := by
  have h := output_eq k (fun _ => true) xs o
  have a : (xs.map BitVec.toNat).filter (fun _ => true) = xs.map BitVec.toNat :=
    List.filter_eq_self.mpr fun _ _ => rfl
  have b : (xs.map BitVec.toNat).filter (fun _ => !true) = [] :=
    List.filter_eq_nil_iff.mpr fun _ _ => by simp
  rw [List.map_const', List.length_map] at h
  simp only [h, result, a, b, List.map_nil, List.reverse_nil, flat_nil, List.nil_append]

private theorem mem_nat (x : BitVec p) (ys : List (BitVec p)) :
    x.toNat ∈ ys.map BitVec.toNat ↔ x ∈ ys := by
  constructor
  · intro m
    obtain ⟨y, hy, e⟩ := List.mem_map.mp m
    exact BitVec.toNat_inj.mp e ▸ hy
  · exact List.mem_map_of_mem

def flags (U A C : List (BitVec p)) :=
  U.map fun x => decide (x ∈ A ∨ x ∈ C)

theorem flags_eq (U A C : List (BitVec p)) :
    flags U A C = (U.map BitVec.toNat).map fun x =>
      decide (x ∈ A.map BitVec.toNat ∨ x ∈ C.map BitVec.toNat) := by
  simp only [flags, List.map_map, Function.comp_def, mem_nat]

/-- Take dictionary-format tapes with a bit per name. Process the three
lists in this order so the first two blocks sit below the bridges. -/
def prepare (p : Nat) (a c u : Tape) (as cs us : List Bool) : Bank :=
  let first := output .inlet p as a ([], [])
  let second := output .outlet p cs c first
  output .through p us u second

def stacks (U A C : List (BitVec p)) : Bank :=
  prepare p (Dict.file A) (Dict.file C) (Dict.file U)
    (List.replicate A.length true) (List.replicate C.length true) (flags U A C)

theorem stacks_eq (U A C : List (BitVec p)) :
    let ns := U.map BitVec.toNat
    let a := A.map BitVec.toNat
    let c := C.map BitVec.toNat
    stacks U A C =
      (flat p (Copies.terminals ns a c).reverse, flat p ((free ns a c).map bridge).reverse) := by
  have neg (a c : List Nat) :
      (fun x => !decide (x ∈ a ∨ x ∈ c)) = (fun x => decide (x ∉ a ∧ x ∉ c)) := by
    funext x
    simp
  dsimp only [stacks, prepare]
  rw [terminals, terminals, flags_eq, output_eq]
  simp only [result, neg, Copies.terminals, free, List.reverse_append,
    Links.flat_append, List.append_nil, List.append_assoc]
  rfl

/-- Compose the stacks with the packet links and all three capacity passes.
The surviving lists, routing flags and clocks are inputs. -/
theorem network_pass (es : List (Row p w)) (U A C : List (BitVec p)) (r : Nat) :
    let ns := U.map BitVec.toNat
    let a := A.map BitVec.toNat
    let c := C.map BitVec.toNat
    let adj := Build.graph names es
    let suffix := Copies.output p r (links adj ns).length (Copies.linkTape es U) []
    let mid := Copies.output p r (Copies.terminals ns a c).length (stacks U A C).1 suffix
    Copies.output p 0 (free ns a c).length (stacks U A C).2 mid =
      flat p (network adj ns a c r) := by
  dsimp only
  rw [stacks_eq]
  simpa only [List.length_map] using
    Copies.network_pass es U (A.map BitVec.toNat) (C.map BitVec.toNat) r

/-! ### One controller for all three lists

The active input is one of three fixed pairs of stacks. Relabel the
next pair by changing the kind at a phase boundary. No symbol moves in
the switch. Count the pending inputs in the storage bound.
-/

abbrev Feed := List Bool × Tape

structure Program where
  kind : Kind
  live : State
  outlet : Feed
  through : Feed
  deriving DecidableEq, Repr

def empty : Feed := ([],[])

def dispatch (s : Program) : Option Program :=
  match step s.kind s.live with
  | some t => some {s with live := t}
  | none => match s.live with
    | ⟨.done,p,[],[],[],[],o⟩ => match s.kind with
      | .inlet => some ⟨.outlet, start p s.outlet.1 s.outlet.2 o, empty, s.through⟩
      | .outlet => some ⟨.through, start p s.through.1 s.through.2 o, s.outlet, empty⟩
      | .through => none
    | _ => none

def feedSize (a : Feed) := a.1.length+2*a.2.length

def total (s : Program) := cells s.live + feedSize s.outlet + feedSize s.through
def reserve (s : Program) := credit s.live + feedSize s.outlet + feedSize s.through

private theorem dispatch_mono (s t : Program) (e : dispatch s = some t) :
    reserve s ≤ reserve t := by
  unfold dispatch at e
  split at e
  · rename_i v h
    cases e
    exact Nat.add_le_add_right (Nat.add_le_add_right (monotone _ _ _ h) _) _
  · split at e
    · split at e <;> first | contradiction |
        (cases e; simp only [reserve, *, credit, start, cells, empty, feedSize, List.length_nil]; omega)
    · contradiction

private theorem dispatch_bound {s t : Program} {n : Nat} (h : Run dispatch s n t) :
    Span dispatch total (reserve t) s n t ∧ reserve s ≤ reserve t := by
  have covered (x : Program) : total x ≤ reserve x :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _
  induction h with
  | nil => exact ⟨.stop (covered _),Nat.le_refl _⟩
  | next e _ ih =>
    have le := Nat.le_trans (dispatch_mono _ _ e) ih.2
    exact ⟨.next (Nat.le_trans (covered _) le) e ih.1,le⟩

private theorem dispatch_run {k : Kind} {s t : State} {n : Nat} (a b : Feed)
    (h : Run (step k) s n t) : Run dispatch ⟨k,s,a,b⟩ n ⟨k,t,a,b⟩ := by
  induction h with
  | nil => exact .nil _
  | next e _ ih => exact .next (by simp only [dispatch,e]) ih

def beginRun (p : Nat) (a c u : Tape) (as cs us : List Bool) : Program :=
  ⟨.inlet, start p as a ([],[]), (cs,c), (us,u)⟩

def endRun (p : Nat) (o : Bank) : Program :=
  ⟨.through, finish p o, empty, empty⟩

def launch (U A C : List (BitVec p)) :=
  beginRun p (Dict.file A) (Dict.file C) (Dict.file U)
    (List.replicate A.length true) (List.replicate C.length true) (flags U A C)

theorem launch_halt (p : Nat) (o : Bank) : dispatch (endRun p o) = none := rfl

private theorem stage (k : Kind) (f : Nat → Bool) (xs : List (BitVec p)) (o : Bank) :
    let bs := (xs.map BitVec.toNat).map f
    let z := output k p bs (Dict.file xs) o
    Run (step k) (start p bs (Dict.file xs) o) (time p xs.length) (finish p z) ∧
      size z = xs.length*Copies.width p + size o := by
  dsimp only
  rw [output_eq]
  exact ⟨call k f xs o, result_size k f xs o⟩

theorem launch_run (U A C : List (BitVec p)) :
    let n := A.length+C.length+U.length
    Run dispatch (launch U A C) (n*(3*p+6)+5) (endRun p (stacks U A C)) ∧
    size (stacks U A C) = n*Copies.width p := by
  let i := output .inlet p (List.replicate A.length true) (Dict.file A) ([],[])
  let j := output .outlet p (List.replicate C.length true) (Dict.file C) i
  have a := stage .inlet (fun _ => true) A ([],[])
  have b := stage .outlet (fun _ => true) C i
  have d := stage .through (fun x => decide (x ∈ A.map BitVec.toNat ∨ x ∈ C.map BitVec.toNat)) U j
  dsimp only at a b d ⊢
  rw [List.map_const', List.length_map] at a b
  rw [← flags_eq] at d
  constructor
  · let u := (flags U A C, Dict.file U)
    let c := (List.replicate C.length true, Dict.file C)
    have x := dispatch_run c u a.1
    have y := dispatch_run empty u b.1
    have z := dispatch_run empty empty d.1
    rw [show (A.length+C.length+U.length)*(3*p+6)+5 =
          time p A.length+(time p C.length+(time p U.length+1)+1) by
          simp only [time,Nat.add_mul]; omega]
    exact x.append (.next rfl (y.append (.next rfl z)))
  · have ni : size i = A.length*Copies.width p + size ([],[]) := a.2
    have nj : size j = C.length*Copies.width p + size i := b.2
    change size (output .through p (flags U A C) (Dict.file U) j) = _
    rw [d.2, nj, ni, show size ([],[]) = 0 from rfl, Nat.add_mul, Nat.add_mul]
    omega

theorem launch_pass (U A C : List (BitVec p)) :
    let n := A.length+C.length+U.length
    Span dispatch total (space p n 0) (launch U A C) (n*(3*p+6)+5)
      (endRun p (flat p (Copies.terminals (U.map BitVec.toNat) (A.map BitVec.toNat)
        (C.map BitVec.toNat)).reverse, flat p ((free (U.map BitVec.toNat)
          (A.map BitVec.toNat) (C.map BitVec.toNat)).map bridge).reverse)) := by
  obtain ⟨run,eq⟩ := launch_run U A C
  have h := (dispatch_bound run).1
  have peakEq : reserve (endRun p (stacks U A C)) = space p (A.length+C.length+U.length) 0 := by
    simp [reserve,endRun,finish,credit,cells,empty,feedSize,space,eq]
  rw [peakEq, stacks_eq] at h
  exact h

/-! ### Clocks and initial flow keys

The arc clock advances once per step. Build one node width on the way
out and restore the original name clock on the way back. Push the two
exceptional tagged words in parallel with the node clock.
-/
namespace Clocks

inductive Phase where
  | count | restore | first | last | done
  deriving DecidableEq, Repr

structure Registers where
  pc : Phase
  clock : Nat
  spent : Nat
  node : Nat
  arc : Nat
  source : Tape
  sink : Tape
  deriving DecidableEq, Repr

def start (p : Nat) : Registers := ⟨.count,p,0,0,0,[],[]⟩

def finish (p : Nat) : Registers :=
  ⟨.done,p,0,p+2,Copies.width p,Links.node p .source,Links.node p .sink⟩

def step (s : Registers) : Option Registers :=
  match s.pc with
  | .count => match s.clock with
    | c+1 => some {s with
        clock := c, spent := s.spent+1, node := s.node+1, arc := s.arc+1
        source := (false,false)::s.source, sink := (false,false)::s.sink}
    | 0 => some {s with
        pc := .restore, node := s.node+1, arc := s.arc+1
        source := (false,false)::s.source, sink := (true,true)::s.sink}
  | .restore => match s.spent with
    | c+1 => some {s with clock := s.clock+1, spent := c, arc := s.arc+1}
    | 0 => some {s with
        pc := .first, node := s.node+1, arc := s.arc+1
        source := (false,false)::s.source, sink := (false,false)::s.sink}
  | .first => some {s with pc := .last, arc := s.arc+1}
  | .last => some {s with pc := .done, arc := s.arc+1}
  | .done => none

def cells (s : Registers) :=
  s.clock+s.spent+s.node+s.arc+2*(s.source.length+s.sink.length)+3

theorem halt (p : Nat) : step (finish p) = none := rfl

theorem monotone (s t : Registers) (e : step s = some t) : cells s ≤ cells t := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq, reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp only [cells, *, List.length_cons] <;> omega)

private theorem bounded {s t : Registers} {n : Nat} (h : Run step s n t) :
    Span step cells (cells t) s n t := by
  induction h with
  | nil => exact .stop (Nat.le_refl _)
  | next e _ ih =>
    exact .next (Nat.le_trans (monotone _ _ e) (ih.bound (.nil _) (Nat.zero_le _))) e ih

private theorem count (p k m a : Nat) (s t : Tape) :
    Run step ⟨.count,p,k,m,a,s,t⟩ (p+1)
      ⟨.restore,0,k+p,m+p+1,a+p+1,(false,false)::(List.replicate p (false,false) ++ s),
        (true,true)::(List.replicate p (false,false) ++ t)⟩ := by
  induction p generalizing k m a s t with
  | zero => exact .one rfl
  | succ p ih =>
    simp only [List.replicate_succ', List.append_assoc, List.singleton_append,
      show k+(p+1) = k+1+p by omega, show m+(p+1) = m+1+p by omega,
      show a+(p+1) = a+1+p by omega]
    exact .next rfl (ih _ _ _ _ _)

private theorem restore (p k m a : Nat) (s t : Tape) :
    Run step ⟨.restore,k,p,m,a,s,t⟩ (p+3)
      ⟨.done,k+p,0,m+1,a+p+3,(false,false)::s,(false,false)::t⟩ := by
  induction p generalizing k a with
  | zero => exact .next rfl (.next rfl (.one rfl))
  | succ p ih =>
    rw [show k+(p+1) = k+1+p by omega, show a+(p+1) = a+1+p by omega]
    exact .next rfl (ih _ _)

private theorem zeros (p : Nat) :
    Dict.entry (BitVec.ofNat p 0) = List.replicate p (false,false) := by
  apply List.ext_getElem
  · simp [Dict.length_entry]
  · intro i h g
    simp [Dict.entry,word,Dict.copy]

theorem call (p : Nat) : Run step (start p) (2*p+4) (finish p) := by
  let v := List.replicate p (false,false)
  have a := count p 0 0 0 [] []
  simp only [Nat.zero_add, List.append_nil] at a
  have b := restore p 0 (p+1) (p+1) ((false,false)::v) ((true,true)::v)
  rw [Nat.zero_add, show p+1+p+3 = Copies.width p by unfold Copies.width; omega] at b
  rw [show 2*p+4 = p+1+(p+3) by omega, finish]
  simp only [Links.node, Links.tag, Links.name, Links.num, zeros]
  exact a.append b

theorem peak (p : Nat) : cells (finish p) = 8*p+17 := by
  simp only [cells, finish, Links.length_node, Copies.width]
  omega

theorem pass (p : Nat) : Span step cells (8*p+17) (start p) (2*p+4) (finish p) := by
  rw [← peak p]
  exact bounded (call p)

end Clocks

end URMBitRun.Graph.Bridges

#print axioms URMBitRun.Graph.Bridges.words_eq
#print axioms URMBitRun.Graph.Bridges.step
#print axioms URMBitRun.Graph.Bridges.halt
#print axioms URMBitRun.Graph.Bridges.short
#print axioms URMBitRun.Graph.Bridges.cells
#print axioms URMBitRun.Graph.Bridges.monotone
#print axioms URMBitRun.Graph.Bridges.call
#print axioms URMBitRun.Graph.Bridges.result_size
#print axioms URMBitRun.Graph.Bridges.peak
#print axioms URMBitRun.Graph.Bridges.pass
#print axioms URMBitRun.Graph.Bridges.eval_exact
#print axioms URMBitRun.Graph.Bridges.output_eq
#print axioms URMBitRun.Graph.Bridges.flags_eq
#print axioms URMBitRun.Graph.Bridges.stacks_eq
#print axioms URMBitRun.Graph.Bridges.network_pass
#print axioms URMBitRun.Graph.Bridges.dispatch
#print axioms URMBitRun.Graph.Bridges.total
#print axioms URMBitRun.Graph.Bridges.launch_halt
#print axioms URMBitRun.Graph.Bridges.launch_run
#print axioms URMBitRun.Graph.Bridges.launch_pass
#print axioms URMBitRun.Graph.Bridges.Clocks.step
#print axioms URMBitRun.Graph.Bridges.Clocks.cells
#print axioms URMBitRun.Graph.Bridges.Clocks.halt
#print axioms URMBitRun.Graph.Bridges.Clocks.monotone
#print axioms URMBitRun.Graph.Bridges.Clocks.call
#print axioms URMBitRun.Graph.Bridges.Clocks.peak
#print axioms URMBitRun.Graph.Bridges.Clocks.pass
