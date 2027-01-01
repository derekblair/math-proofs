import URMPostorderGraphPlanner
import URMPostorderGraphPlan

/-!
Executable interpretation of the successful state, without rerunning
search. Reverse preorder presents the right subtree first. Trial counts
do not enter record grouping or numbering. The interpretation is at
list level and carries no charge for grouping or slot assignment.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Unpack
open URMSeparator
open Frame (Item Stack)
variable {p w : Nat}

def decode (p : Nat) : Stack → Item → List Bags → Option (List Bags)
  | [],x,r => if x = Frame.empty then some r else none
  | .mark::s,x,r => decode p s {x with n := x.n+1} r
  | .bit a::s,x,r => decode p s {x with data := a::x.data} r
  | .stop false::s,x,r =>
    decode p s Frame.empty (.bag (Index.read p x.n x.data) 0 .empty .empty :: r)
  | .stop true::s,x,l::u::r =>
    decode p s Frame.empty (.bag (Index.read p x.n x.data) 0 l u :: r)
  | .stop true::_,_,_ => none

def strip : Bags → Bags
  | .empty => .empty
  | .bag xs _ l r => .bag xs 0 (strip l) (strip r)

private theorem consume (p : Nat) {s t : Frame.State} {n : Nat} (a : Run Frame.pop s n t)
    (r : List Bags) : decode p s.2 s.1 r = decode p t.2 t.1 r := by
  induction a with
  | nil => rfl
  | @next x y z n e _ ih =>
    apply Eq.trans _ ih
    obtain ⟨⟨m,v⟩,s⟩ := x
    cases s with
    | nil => cases e
    | cons a t => cases a <;> cases e <;> rfl

private theorem one (b : Bool) (U : List (BitVec p)) (s : Stack) (r : List Bags) :
    decode p (Frame.save b (Frame.item U) s) Frame.empty r =
      decode p (.stop b :: s) (Frame.item U) r :=
  consume p (Frame.pass b (Frame.item U) s).2.run r

theorem decoded {d : Bags} {s t : Stack} (h : Traversal.Written p d s t) (r : List Bags) :
    decode p t Frame.empty r = decode p s Frame.empty (strip d :: r) := by
  induction h generalizing r with
  | leaf U o =>
    rw [one,decode,Frame.item,Index.read_file]; rfl
  | fork U z _ _ left right =>
    rw [right,left,one,decode,Frame.item,Index.read_file]; rfl

private theorem covered {E : Type} (f : E → Nat × Nat) (d : Bags) :
    Shape.covered f (strip d) = Shape.covered f d := by
  funext e
  induction d with
  | empty => rfl
  | bag s n l r a b => rw [strip,Shape.covered,Shape.covered,a,b]

theorem assign {E : Type} (f : E → Nat × Nat) (d : Bags) (es : List E) :
    Shape.assign f (strip d) es = Shape.assign f d es := by
  induction d generalizing es with
  | empty => rfl
  | bag s n l r a b => rw [strip,Shape.assign,Shape.assign,covered,a,b]

def records (a : First.Park) (c : Agenda.Context) : List (Row c.width a.width) :=
  let i := c.edges.unzip
  rows c.width a.width c.rows ⟨i.1,i.2,a.required,a.allowed,a.score⟩

theorem rows_eq (es : List (Row p w)) (tail : Trial.Word) (k : Nat) :
    records (First.parked es tail) (Descent.context es k) = es := by
  simp only [records,First.parked,Descent.context,Weave.endpoints,(Probe.layout es).1]
  exact recover es

def number (a : First.Park) (c : Agenda.Context) (d : Bags) : Plan :=
  let q := Shape.assign names d (records a c)
  ⟨a.tail,c.width,a.width,q.width names,Slots.number names q⟩

def read : Planner.State → Option Plan
  | .search a (.done c _ o) => match decode c.width o Frame.empty [] with
    | some [d] => some (number a c d)
    | _ => none
  | _ => none

/-- The framed output recovers exactly the numbered plan, including
the occurrence order, widths, masks, signed words and untouched suffix. -/
theorem agree (es : List (Row p w)) (tail : Trial.Word) {o : Stack}
    (h : Traversal.Written p (Build.search (Build.graph names es) (Build.labels names es)).2.2 [] o)
    (k : Nat) : read (Planner.finish es tail k o) = plan (packet es ++ tail) := by
  have eq := decoded h []
  rw [decode,ite_eq_left rfl] at eq
  rw [Planner.finish,read,show (Descent.context es k).width = p from rfl,eq,plan,grouped]
  simp only [Option.map_some,number]
  rw [rows_eq es tail k]
  erw [assign names (Build.search (Build.graph names es) (Build.labels names es)).2.2 es]
  rfl

theorem fromPacket (es : List (Row p w)) (tail : Trial.Word) :
    let N := (packet es).length
    let u := Build.labels names es
    let j := (Build.search (Build.graph names es) u).2.1
    let s := Planner.start (packet es ++ tail)
    ∃ n y, n ≤ Planner.time N p es.length u.length j ∧ Run Planner.step s n y ∧
      Planner.step y = none ∧ read y = plan (packet es ++ tail) ∧
      ∀ i z, Run Planner.step s i z → i ≤ n ∧
        Planner.Fits (Planner.space N tail.length p es.length u.length j) z := by
  obtain ⟨n,o,l,r,h,_,_,_,b⟩ := Planner.pass es tail
  exact ⟨n,_,l,r,Planner.halt _ _ _ _,agree es tail h _,b⟩

end URMBitRun.Graph.Unpack

#print axioms URMBitRun.Graph.Unpack.decode
#print axioms URMBitRun.Graph.Unpack.decoded
#print axioms URMBitRun.Graph.Unpack.assign
#print axioms URMBitRun.Graph.Unpack.rows_eq
#print axioms URMBitRun.Graph.Unpack.read
#print axioms URMBitRun.Graph.Unpack.agree
#print axioms URMBitRun.Graph.Unpack.fromPacket
