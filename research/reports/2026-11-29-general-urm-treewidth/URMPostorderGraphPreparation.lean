import URMPostorderGraphCapacity
import URMPostorderGraphAnswer

/-!
Preparation from physical inputs. The assignment, allowance, dictionary
and graph are lent to the active pass, never simultaneously retained by
its caller. A handoff changes the owners of a fixed set of stacks.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Preparation
open URMSeparator Trial
open Links (Tape flat)
open Reply (ids live terminals)
variable {p w k q r : Nat} {U : List (BitVec p)} {s : Terminals.Stack}

structure File where
  clock : Nat
  rows : Nat
  input : Tape
  count : Nat
  dict : Tape
  deriving DecidableEq

def file (es : List (Row p w)) (U : List (BitVec p)) : File :=
  ⟨p,es.length,Weave.endpoints es,U.length,Dict.file U⟩

structure Keep where
  count : Nat
  dict : Tape
  choices : Terminals.Stack
  gone : Tape
  z : Nat
  free : List Bool

structure Feed where
  a : Tape
  c : Tape
  left : List Bool
  right : List Bool
  flags : List Bool

structure Saved where
  base : Keep
  rows : Nat
  input : Tape
  n : Nat
  m : Nat
  twin : Tape

def Saved.file (a : Saved) (c : Nat) : File := ⟨c,a.rows,a.input,a.base.count,a.base.dict⟩

structure Keys where
  clock : Nat
  node : Nat
  source : Tape
  sink : Tape

inductive State where
  | route (m : Nat) (i : Tape) (r : Nat) (t : Survivors.State)
  | weave (a : Keep) (b : Feed) (r : Nat) (t : Weave.State)
  | bridge (a : Saved) (l : Tape) (r : Nat) (t : Bridges.Program)
  | clocks (a : Saved) (l : Tape) (b : Bridges.Bank) (r : Nat) (t : Bridges.Clocks.Registers)
  | copy (a : Saved) (keys : Keys) (t : Capacity.State)

def start (x : File) (s : Terminals.Stack) (r : Nat) :=
  State.route x.rows x.input r (Survivors.start x.clock x.count x.dict s)

def hold (t : Survivors.State) : Keep :=
  ⟨t.saved,t.out.input,t.choices,t.out.gone,t.out.z,t.out.free⟩

def feed (b : Survivors.Bank) : Feed := ⟨b.left,b.right,b.a,b.c,b.terminal⟩

def keys (t : Bridges.Clocks.Registers) : Keys := ⟨t.clock,t.node,t.source,t.sink⟩

def step : State → Option State
  | .route m i r t => match Survivors.step t with
    | some y => some (.route m i r y)
    | none => some (.weave (hold t) (feed t.out) r
        (.first (Weave.load ⟨t.clock,t.out.n,t.out.m,t.out.live,t.out.twin,m⟩ i)))
  | .weave a b r t => match Weave.step t with
    | some y => some (.weave a b r y)
    | none => match t with
      | .write m i x =>
        some (.bridge ⟨a,m,i,x.left,x.right,x.t.b⟩ x.out r
          (Bridges.beginRun x.clock b.a b.c x.t.a b.left b.right b.flags))
      | _ => none
  | .bridge a l r t => match Bridges.dispatch t with
    | some y => some (.bridge a l r y)
    | none => some (.clocks a l t.live.out r (Bridges.Clocks.start t.live.clock))
  | .clocks a l b r t => match Bridges.Clocks.step t with
    | some y => some (.clocks a l b r y)
    | none => some (.copy a (keys t) (Capacity.start t.arc r l b.1 b.2))
  | .copy a c t => (Capacity.step t).map (.copy a c)

def Keep.cells (a : Keep) :=
  a.count+2*(a.dict.length+a.choices.length+a.gone.length)+a.z+a.free.length
def Feed.cells (b : Feed) :=
  2*(b.a.length+b.c.length)+b.left.length+b.right.length+b.flags.length
def Saved.cells (a : Saved) :=
  a.base.cells+a.rows+2*a.input.length+a.n+a.m+2*a.twin.length
def Keys.cells (c : Keys) := c.clock+c.node+2*(c.source.length+c.sink.length)

def cells : State → Nat
  | .route m i r t => m+2*i.length+r+Survivors.cells t+3
  | .weave a b r t => a.cells+b.cells+r+Weave.cells t+3
  | .bridge a l r t => a.cells+2*l.length+r+Bridges.total t+3
  | .clocks a l b r t => a.cells+2*l.length+2*Bridges.size b+r+Bridges.Clocks.cells t+3
  | .copy a c t => a.cells+c.cells+Capacity.cells t+3

def space (p m d k : Nat) :=
  m+2*(m*p)+k+Survivors.space p d d+Weave.space p m d+Bridges.space p (3*d) 0+
    (8*p+17)+Capacity.space p k (VertexCut.limit d k)+3

def time (p m d k : Nat) :=
  Survivors.time p d d + Weave.time p m d (d*d) + (3*d*(3*p+6)+5) +
    (2*p+4) + Capacity.time p k (d*d) (3*d) d + 4

def bank (U : List (BitVec p)) (q : Nat) (s : Terminals.Stack) :=
  Survivors.result U (U.take q) s

def retained (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (s : Terminals.Stack) : Saved :=
  let b := bank U q s
  ⟨hold (Survivors.finish p U.length s b),es.length,Weave.endpoints es,b.n,b.m,b.twin⟩

def finish (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (s : Terminals.Stack) (r : Nat) :=
  State.copy (retained es U q s) (keys (Bridges.Clocks.finish p))
    (.done (Copies.width p) (Reply.input es U q s r) r r)

theorem halt (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (s : Terminals.Stack) (r : Nat) :
    step (finish es U q s r) = none := rfl

private theorem gridBounds (p m v d l : Nat) (hv : v ≤ d) (hl : l ≤ d*d) :
    Weave.time p m v l ≤ Weave.time p m d (d*d) ∧
    Weave.space p m v ≤ Weave.space p m d := by
  have sweep : Sweep.time v v p m ≤ Sweep.time d d p m :=
    Nat.add_le_add_right (Nat.mul_le_mul hv (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hv) _) _) _)) _
  have links : Links.time p v v l ≤ Links.time p d d (d*d) := by
    unfold Links.time Links.row
    have a := Nat.mul_le_mul_right (Links.pair p + Links.move p) hv
    have b := Nat.mul_le_mul hv (Nat.add_le_add_right (Nat.add_le_add_right a (2*Links.move p)) 2)
    have c := Nat.mul_le_mul_right (Links.move p) hv
    have e := Nat.mul_le_mul_left (Links.hit p) hl
    omega
  have vv := Nat.mul_le_mul hv hv
  have vp := Nat.mul_le_mul_right p hv
  have vl := Nat.mul_le_mul_left (Links.hit p) vv
  unfold Weave.time Weave.space Matrix.time Sweep.space
  constructor <;> omega

private theorem capacityBounds (p r k l t f d n : Nat)
    (hr : r ≤ k) (hl : l ≤ d*d) (ht : t ≤ 3*d) (hf : f ≤ d)
    (hn : n ≤ VertexCut.limit d k) :
    Capacity.time p r l t f ≤ Capacity.time p k (d*d) (3*d) d ∧
    Capacity.space p r n ≤ Capacity.space p k (VertexCut.limit d k) := by
  have unit : Copies.cost p r ≤ Copies.cost p k := by
    have := Nat.mul_le_mul_right (2*Copies.width p+2) (show r+1 ≤ k+1 by omega)
    unfold Copies.cost
    omega
  have a := Nat.mul_le_mul hl unit
  have b := Nat.mul_le_mul ht unit
  have c := Nat.mul_le_mul_right (Copies.cost p 0) hf
  have e := Nat.mul_le_mul_left (Copies.width p) hn
  unfold Capacity.time Capacity.space Copies.time
  constructor <;> omega

private theorem woven (d : Keep) (m : Nat) (i : Tape) (p : Nat) (V : List (BitVec p)) (l : Tape) :
    Saved.cells ⟨d,m,i,V.length,V.length,Dict.file V⟩+2*l.length ≤
      d.cells + Weave.cells (Weave.finish m i V l) := by
  simp only [Saved.cells,Weave.cells,Weave.finish,Links.finish,Links.cells,Links.T.len,List.length_nil]
  omega

private theorem routed (p d : Nat) (s : Terminals.Stack) (b : Survivors.Bank) :
    (hold (Survivors.finish p d s b)).cells+(feed b).cells ≤
      Survivors.cells (Survivors.finish p d s b) := by
  simp only [Keep.cells,Feed.cells,hold,feed,Survivors.cells,Survivors.finish,List.length_nil]
  omega

private theorem bridged (p : Nat) (b : Bridges.Bank) :
    2*Bridges.size b ≤ Bridges.total (Bridges.endRun p b) := by
  simp only [Bridges.total,Bridges.endRun,Bridges.cells,Bridges.finish]
  omega

set_option maxHeartbeats 2400000 in
/-- A bounded launch with the actual three arc stacks. Both counters
at the return have height r. The original assignment is back in place. -/
theorem pass (es : List (Row p w)) (nd : (ids U).Nodup)
    (len : s.length = (U.take q).length) (le : r ≤ k) :
    ∃ n ≤ time p es.length U.length k,
      Span step cells (space p es.length U.length k)
        (start (file es U) s r) n (finish es U q s r) := by
  let d := U.length
  let m := es.length
  let i := Weave.endpoints es
  let a := retained es U q s
  let b := bank U q s
  let y := Survivors.finish p d s b
  let h := hold y
  let g := feed b
  let V := live U q s
  let A := terminals U q s true
  let C := terminals U q s false
  let L := Weave.edges es V
  let T := Copies.terminals (ids V) (ids A) (ids C)
  let F := (VertexCut.free (ids V) (ids A) (ids C)).map VertexCut.bridge
  let l := flat p L.reverse
  let pair := (flat p T.reverse,flat p F.reverse)
  let c := Bridges.Clocks.finish p
  let K := space p m d k
  let Q := fun x => cells x ≤ K
  have hi : i.length = m*p := Query.tape_length es
  have hw : (U.take q).length ≤ d := (List.take_sublist q U).length_le
  have hs : s.length ≤ d := len ▸ hw
  have hv : V.length ≤ d := List.length_filter_le _ _
  have ha : A.length ≤ d := Nat.le_trans (List.length_filter_le _ _) hw
  have hc : C.length ≤ d := Nat.le_trans (List.length_filter_le _ _) hw
  have hl : L.length ≤ d*d := Nat.le_trans (Weave.count es V) (Nat.mul_le_mul hv hv)
  have ht : T.length ≤ 3*d := by
    simp only [T,Copies.terminals,List.length_append,List.length_map]
    have z := List.length_filter_le (fun x => decide (x ∈ ids A ∨ x ∈ ids C)) (ids V)
    simp only [ids,List.length_map] at z ⊢
    omega
  have hf : F.length ≤ d := by
    rw [List.length_map]
    apply Nat.le_trans (List.length_filter_le _ _)
    simpa only [ids,List.length_map] using hv
  have eq : Capacity.output r L T F = Reply.arcs es U q s r :=
    (Copies.network_eq (Build.graph names es) (ids V) (ids A) (ids C) r).symm
  obtain ⟨wt,ws⟩ := gridBounds p m V.length d L.length hv hl
  obtain ⟨ct,cs⟩ := capacityBounds p r k L.length T.length F.length d
    (Capacity.output r L T F).length le hl ht hf (by rw [eq]; exact Client.limit _ _ _ _ le)
  have bs : Bridges.space p (A.length+C.length+V.length) 0 ≤ Bridges.space p (3*d) 0 :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)) _) _
  have ss : Survivors.space p d s.length ≤ Survivors.space p d d := by
    unfold Survivors.space; omega
  have u := Survivors.prefix_pass U q nd len
  have v := Weave.pass es V
  have j := Bridges.launch_pass V A C
  have f := Bridges.Clocks.pass p
  have z := Capacity.pass p r L T F
  have uh : h.cells+g.cells ≤ Survivors.space p d d :=
    Nat.le_trans (routed _ _ _ b) (Nat.le_trans (u.bound u.run (Nat.le_refl _)) ss)
  have av : a.cells+2*l.length ≤ h.cells+Weave.space p m d :=
    Nat.le_trans (woven h m i p V l)
      (Nat.add_le_add_left (Nat.le_trans (v.bound v.run (Nat.le_refl _)) ws) _)
  have bj : 2*Bridges.size pair ≤ Bridges.space p (3*d) 0 :=
    Nat.le_trans (bridged p pair) (Nat.le_trans (j.bound j.run (Nat.le_refl _)) bs)
  have cf : (keys c).cells ≤ 8*p+17 := by
    have e : Bridges.Clocks.cells c = 8*p+17 := Bridges.Clocks.peak p
    simp only [Keys.cells,keys,Bridges.Clocks.cells] at e ⊢
    omega
  have u₁ := Segment.stage (g := step) (Q := Q) u (State.route m i r)
    (by intro x e; change Survivors.cells x ≤ Survivors.space p d s.length at e
        simp only [Q,cells,K,space]; omega)
    (by intro x y e; simp only [step,e])
    (z := .weave h g r (.first (Sweep.start m V V i))) rfl
  have v₁ := Segment.stage (g := step) (Q := Q) v (State.weave h g r)
    (by intro x e; change Weave.cells x ≤ Weave.space p m V.length at e
        simp only [Q,cells,K,space]; omega)
    (by intro x y e; simp only [step,e])
    (z := .bridge a l r (Bridges.launch V A C)) rfl
  have j₁ := Segment.stage (g := step) (Q := Q) j (State.bridge a l r)
    (by intro x e; simp only [Q,cells,K,space]; omega)
    (by intro x y e; simp only [step,e])
    (z := .clocks a l pair r (Bridges.Clocks.start p)) rfl
  have f₁ := Segment.stage (g := step) (Q := Q) f (State.clocks a l pair r)
    (by intro x e; simp only [Q,cells,K,space]; omega)
    (by intro x y e; simp only [step,e])
    (z := .copy a (keys c) (Capacity.start (Copies.width p) r l pair.1 pair.2)) rfl
  have z₁ := z.lift (g := step) (space := cells) (limit := K) (State.copy a (keys c))
    (by intro x e; simp only [cells,K,space]; omega)
    (by intro x y e; simp only [step,e,Option.map_some])
  have tr := ((((u₁.append v₁).append j₁).append f₁).close (size := cells)
    (z₁.bound (.nil _) (Nat.zero_le _))).append z₁
  rw [eq,← Reply.input_eq es r nd len] at tr
  refine ⟨_,?_,tr⟩
  have bt := Nat.mul_le_mul_right (3*p+6) (show A.length+C.length+V.length ≤ 3*d by omega)
  unfold time Survivors.time
  dsimp only [V,L,m,d] at *
  omega

end URMBitRun.Graph.Preparation

#print axioms URMBitRun.Graph.Preparation.step
#print axioms URMBitRun.Graph.Preparation.halt
#print axioms URMBitRun.Graph.Preparation.pass
