import URMPostorderGraphExchange

/-!
From a single pair of endpoint columns and the two survivor files to
the reversed link stack. Both changes of orientation move the actual
cells. The matrix consumes the two saved answers. No table, link count,
or logical list is an input to the dispatcher.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Weave
open Trial URMSeparator
open Links (Tape)
variable {p w : Nat}

structure Rack where
  clock : Nat
  left : Nat
  right : Nat
  a : Tape
  b : Tape
  rows : Nat

def park (s : Sweep.State) : Rack := ⟨s.clock,s.left,s.right,s.a,s.b,s.probe.todo⟩

def load (d : Rack) (i : Tape) : Sweep.State :=
  ⟨.pop .load,d.clock,0,d.left,d.right,0,0,0,d.a,d.b,[],[],[],[],[],
    ⟨.done,d.rows,0,[],[],i,[],true,false⟩,[]⟩

def writer (d : Rack) (tab : List Bool) : Links.State :=
  ⟨.pop .load,d.clock,0,d.left,d.right,0,0,0,⟨d.a,d.b,[],[],[],[]⟩,[],tab,[]⟩

inductive State where
  | first (s : Sweep.State)
  | swap (d : Rack) (u : List Bool) (s : Exchange.State)
  | second (u : List Bool) (s : Sweep.State)
  | restore (d : Rack) (u v : List Bool) (s : Exchange.State)
  | join (d : Rack) (i : Tape) (s : Matrix.State)
  | write (m : Nat) (i : Tape) (s : Links.State)

def step : State → Option State
  | .first s => match Sweep.step s with
    | some t => some (.first t)
    | none => some (.swap (park s) s.out (.out s.probe.input []))
  | .swap d u s => match s with
    | .done i => some (.second u (load d i))
    | _ => (Exchange.step s).map (.swap d u)
  | .second u s => match Sweep.step s with
    | some t => some (.second u t)
    | none => some (.restore (park s) u s.out (.out s.probe.input []))
  | .restore d u v s => match s with
    | .done i => some (.join d i (Matrix.start u v))
    | _ => (Exchange.step s).map (.restore d u v)
  | .join d i s => match Matrix.step s with
    | some t => some (.join d i t)
    | none => some (.write d.rows i (writer d s.out))
  | .write m i s => (Links.step s).map (.write m i)

def rack (d : Rack) := d.clock+d.left+d.right+2*(d.a.length+d.b.length)+d.rows

def cells : State → Nat
  | .first s => Sweep.cells s+3
  | .swap d u s => rack d+u.length+Exchange.cells s+3
  | .second u s => u.length+Sweep.cells s+3
  | .restore d u v s => rack d+u.length+v.length+Exchange.cells s+3
  | .join d i s => rack d+2*i.length+Matrix.cells s+3
  | .write m i s => m+2*i.length+Links.cells s+3

def time (p m v l : Nat) :=
  2*Sweep.time v v p m + 2*(2*(m*p)+2) + Matrix.time v v + Links.time p v v l + 5

def space (p m d : Nat) := 2*Sweep.space m p d d + Links.hit p*(d*d) + 12

def finish (m : Nat) (i : Tape) (V : List (BitVec p)) (o : Tape) :=
  State.write m i (Links.finish p V V o)

def endpoints (es : List (Row p w)) := Probe.tape (columns es)
def edges (es : List (Row p w)) (V : List (BitVec p)) :=
  VertexCut.links (Build.graph names es) (V.map BitVec.toNat)

theorem count (es : List (Row p w)) (V : List (BitVec p)) :
    (edges es V).length ≤ V.length*V.length := by
  rw [edges,← Links.arcs_links,Links.arcs_length,← Links.grid_length (Build.graph names es) V V]
  exact List.count_le_length

private theorem convertTime {s t : State} {c n m : Nat} (h : Span step cells c s n t) (e : n = m) :
    Span step cells c s m t := e ▸ h

theorem pass (es : List (Row p w)) (V : List (BitVec p)) :
    Span step cells (space p es.length V.length)
      (.first (Sweep.start es.length V V (endpoints es)))
      (time p es.length V.length (edges es V).length)
      (finish es.length (endpoints es) V (Links.flat p (edges es V).reverse)) := by
  let i := endpoints es
  let u := (Sweep.table es V V).reverse
  let v := (Sweep.table (es.map Matrix.swap) V V).reverse
  let d : Rack := ⟨p,V.length,V.length,Dict.file V,Dict.file V,es.length⟩
  let K := space p es.length V.length
  let Q := fun x => cells x ≤ K
  have hi : i.length = es.length*p := Query.tape_length es
  have hu : u.length = V.length*V.length := by simp only [u,List.length_reverse,Matrix.table_length]
  have hv : v.length = V.length*V.length := by simp only [v,List.length_reverse,Matrix.table_length]
  have hd : rack d = p+V.length+V.length+2*(V.length*p+V.length*p)+es.length := by
    simp only [rack,d,Dict.length_file]
  have a := Segment.stage (g := step) (Q := Q) (Sweep.sweep es V V) State.first
    (by intro x h; simp only [Q,cells,K,space]; omega)
    (by intro x y e; simp only [step,e]) (z := .swap d u (.out i [])) rfl
  have b := Segment.stage (g := step) (Q := Q) (Exchange.pass i) (State.swap d u)
    (by intro x h; simp only [Q,cells,K,space,Sweep.space]; omega)
    (by intro x y e; cases x <;> first | contradiction | simp only [step,e,Option.map_some])
    (z := .second u (load d (i.map Prod.swap))) rfl
  have c := Segment.stage (g := step) (Q := Q) (Matrix.sweep_transpose es V V) (State.second u)
    (by intro x h; simp only [Q,cells,K,space,Sweep.space] at *; omega)
    (by intro x y e; simp only [step,e]) (z := .restore d u v (.out (i.map Prod.swap) [])) rfl
  have f := Segment.stage (g := step) (Q := Q) (Exchange.restore i) (State.restore d u v)
    (by intro x h; simp only [Q,cells,K,space,Sweep.space]; omega)
    (by intro x y e; cases x <;> first | contradiction | simp only [step,e,Option.map_some])
    (z := .join d i (Matrix.start u v)) rfl
  have j := Segment.stage (g := step) (Q := Q) (Matrix.pass es V V) (State.join d i)
    (by intro x h; unfold Matrix.space at h; simp only [Q,cells,K,space,Sweep.space]; omega)
    (by intro x y e; simp only [step,e])
    (z := .write es.length i (Links.start p V V (Matrix.sym es V V))) rfl
  have l := Links.packet_pass es V V
  rw [Links.arcs_links] at l
  have t := l.lift (g := step) (space := cells) (limit := K) (State.write es.length i)
    (by
      intro x h
      have hc : (Matrix.sym es V V).count true ≤ V.length*V.length := by
        rw [← Matrix.sym_length es V V]
        exact List.count_le_length
      have hb := Nat.mul_le_mul_left (Links.hit p) hc
      rw [Links.space,Matrix.sym_length] at h
      simp only [cells,K,space,Sweep.space]
      omega)
    (by intro x y e; simp only [step,e,Option.map_some])
  have all := ((((a.append b).append c).append f).append j).close (size := cells)
    (t.bound (.nil _) (Nat.zero_le _))
  have tr := all.append t
  rw [hi] at tr
  unfold time edges
  exact convertTime tr (by omega)

end URMBitRun.Graph.Weave

#print axioms URMBitRun.Graph.Weave.step
#print axioms URMBitRun.Graph.Weave.count
#print axioms URMBitRun.Graph.Weave.pass
