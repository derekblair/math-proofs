import URMPostorderGraphInput
import URMPostorderGraphProbe

/-!
Use the endpoint columns as the graph oracle in the separator search.
The query is directed, as in Build.graph. The symmetrization remains
in the separator algorithm. No dense table over the name universe.
-/
namespace URMBitRun.Graph.Probe
open URMSeparator

variable {p w : Nat}

def key (x y : BitVec p) := (word x).reverse.zip (word y).reverse

theorem length_key (x y : BitVec p) : (key x y).length = p := by
  simp [key,length_word]

private theorem unkey (x y : BitVec p) :
    (key x y).unzip = ((word x).reverse,(word y).reverse) :=
  List.unzip_zip (by simp [length_word])

theorem key_eq (x y a b : BitVec p) :
    key x y = key a b ↔ (x.toNat,y.toNat) = (a.toNat,b.toNat) := by
  rw [Prod.mk.injEq,BitVec.toNat_inj,BitVec.toNat_inj]
  constructor
  · intro h
    have hu := congrArg List.unzip h
    rw [unkey,unkey,Prod.mk.injEq] at hu
    have inv (u : BitVec p) : top p (word u).reverse = u := by
      simpa using top_word u []
    exact ⟨(inv x).symm.trans ((congrArg (top p) hu.1).trans (inv a)),
      (inv y).symm.trans ((congrArg (top p) hu.2).trans (inv b))⟩
  · rintro ⟨rfl,rfl⟩; rfl

/-- zip is a view of two equally long stacks, with no materialized copy. -/
def tape (c : Columns) := c.x.zip c.y

def pair (e : Row p w) := key e.1.1 e.1.2

theorem layout (es : List (Row p w)) :
    let c := columns es
    (tape c).unzip = (c.x,c.y) ∧ tape c = (es.reverse.map pair).flatten := by
  unfold columns
  generalize es.reverse = rs
  have lengths : (rs.foldr push {}).x.length = (rs.foldr push {}).y.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.foldr_cons,push,List.length_append,List.length_reverse,length_word,ih]
  refine ⟨List.unzip_zip lengths,?_⟩
  clear lengths
  induction rs with
  | nil => rfl
  | cons e rs ih =>
    simp only [tape,List.foldr_cons,push,List.map_cons,List.flatten_cons]
    rw [List.zip_append (by simp [length_word]),← ih]
    rfl

theorem directed (es : List (Row p w)) (x y : BitVec p) :
    let ts := tape (columns es)
    Span step cells (space es.length p) (start es.length (key x y) ts)
      (time es.length p) (finish es.length (key x y) ts (Build.graph names es x.toNat y.toNat)) := by
  have r := probe (es.reverse.map pair) (key x y) (by
    intro k hk
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hk
    rw [pair,length_key,length_key])
  rw [List.length_map,List.length_reverse,length_key,← (layout es).2,
    List.any_map,List.any_reverse] at r
  have eq : (fun e : Row p w => decide (pair e = key x y)) =
      (fun e => decide (names e = (x.toNat,y.toNat))) := by
    funext e
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]; exact key_eq _ _ _ _
  simp only [Function.comp_def,eq] at r
  exact r

def eval : Nat → State → State
  | 0, s => s
  | k+1, s => eval k ((step s).getD s)

theorem eval_exact {s t : State} {n : Nat} (r : Run step s n t) : eval n s = t := by
  induction r with
  | nil => rfl
  | next e _ ih => rw [eval,e]; exact ih

/-- Only lifting natural names to query words, checking their range and
calling the machine are done by the adapter. These operations outside
the probe trace do not have a bit-cost claim here. -/
def adj (p m : Nat) (c : Columns) : Adj := fun x y =>
  if h : x < 2^p ∧ y < 2^p then
    let q := key (BitVec.ofNatLT x h.1) (BitVec.ofNatLT y h.2)
    (eval (time m p) (start m q (tape c))).seen
  else false

theorem adj_eq (es : List (Row p w)) :
    adj p es.length (columns es) = Build.graph names es := by
  funext x y
  unfold adj
  split
  · rename_i h
    have r := eval_exact (directed es (BitVec.ofNatLT x h.1) (BitVec.ofNatLT y h.2)).run
    exact congrArg State.seen r
  · rename_i h
    symm
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨r,_,hr⟩ := List.any_eq_true.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (of_decide_eq_true hr)
    exact h ⟨r.1.1.isLt,r.1.2.isLt⟩

def group (s : Snapshot) : Result :=
  let es := Setup.decode s
  let a := Build.search (adj s.1.p s.1.todo s.2.2.2.1) (Build.labels names es)
  ⟨s.1.input,s.1.p,s.1.w,a.1,a.2.1,Shape.assign names a.2.2 es⟩

theorem substitute (es : List (Row p w)) (tail : Packet.Bits) :
    (parse (packet es ++ tail)).map group = fromBits (packet es ++ tail) := by
  rw [fromBits,parse_packet,Option.map_some,Option.map_some]
  have eq : adj (Setup.ready es tail ()).1.p (Setup.ready es tail ()).1.todo
      (Setup.ready es tail ()).2.2.2.1 = Build.graph names (Setup.decode (Setup.ready es tail ())) := by
    change adj p es.length (columns es) = Build.graph names (rows p w es.length (columns es))
    rw [recover,adj_eq]
  rw [group,eq]
  rfl

end URMBitRun.Graph.Probe

#print axioms URMBitRun.Graph.Probe.key_eq
#print axioms URMBitRun.Graph.Probe.layout
#print axioms URMBitRun.Graph.Probe.directed
#print axioms URMBitRun.Graph.Probe.adj_eq
#print axioms URMBitRun.Graph.Probe.substitute
