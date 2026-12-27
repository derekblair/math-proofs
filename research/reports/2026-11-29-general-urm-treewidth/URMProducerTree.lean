import URMProducerLayers

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open KeyBits.Canon Dense

/-- The slot schedule has no keys, branch counts, masks or weights.
An edge carries its endpoints in the input order for the dense layout. -/
inductive Outline (b k : ℕ) where
  | leaf
  | add (x : Fin b) (child : Outline b k)
  | drop (x : Fin b) (child : Outline b k)
  | edge (x y : Fin b) (p : Bus (k+1) × Bus (k+1)) (child : Outline b k)
  | join (left right : Outline b k)

variable {b k n m : ℕ}

def pairs : Outline b k → List (Bus (k+1) × Bus (k+1))
  | .leaf => []
  | .add _ c | .drop _ c => pairs c
  | .edge _ _ p c => p::pairs c
  | .join l r => pairs l ++ pairs r

structure Generated (b w n m : ℕ) where
  rows : List (State b)
  data : Script b w n m
  gates : ℕ
  visits : ℕ

def closeNode {α : Type} {w : ℕ} (gates visits : ℕ) (g : BranchGroup b α)
    (make : List (Payload b) → α → Script b w n m) : Generated b w n m :=
  let a := distinctRows g.states
  ⟨a.value,make (g.states.map payload) g.actions,gates+a.gates,visits+g.visits⟩

def startGroup (b w n m : ℕ) : BranchGroup b (Actions w n m) :=
  fixedGroup w n 1 [(⟨0,0,initial b⟩,0,1)]

/-- One bottom-up pass. The control table keeps only representatives.
The raw payloads and action groups go to the branch tape before any
competition can merge positions. -/
def produceGroups (n m : ℕ) : Outline b k → Generated b ((k+1)+(k+1)) n m
  | .leaf => closeNode 0 0 (startGroup b ((k+1)+(k+1)) n m) Script.leaf
  | .add x c =>
    let a := produceGroups n m c
    let g := across a.rows (addGroup ((k+1)+(k+1)) n m x)
    closeNode a.gates a.visits g (Script.one a.data)
  | .drop x c =>
    let a := produceGroups n m c
    let g := across a.rows (dropGroup ((k+1)+(k+1)) n m x)
    closeNode a.gates a.visits g (Script.one a.data)
  | .edge x y p c =>
    let a := produceGroups n m c
    let e := orient k p.1 p.2
    let g := across a.rows (edgeGroup n m e.value x y)
    closeNode (a.gates+e.gates) a.visits g (Script.one a.data)
  | .join l r =>
    let a := produceGroups n m l
    let d := produceGroups n m r
    let g := across a.rows (fun u => across d.rows (joinGroup ((k+1)+(k+1)) n m u))
    closeNode (a.gates+d.gates) (a.visits+d.visits) g (Script.two a.data d.data)

/-- Reference recurrence, used only in the specifications. -/
def openTree : Outline b k → Tree b
  | .leaf => .empty
  | .add x c => .add x (openTree c)
  | .drop x c => .drop x (openTree c)
  | .edge x y _ c => .edge x y false true 0 (openTree c)
  | .join l r => .join (openTree l) (openTree r)

def description (n m : ℕ) : Outline b k → Script b ((k+1)+(k+1)) n m
  | .leaf =>
    .leaf (rawInput m (.empty : Tree b))
      (fixedSeeds ((k+1)+(k+1)) n (m := m) [(key (initial b),0,1)])
  | .add x c =>
    .one (description n m c) (rawInput m (.add x (openTree c)))
      ((keys m (openTree c)).map fun u => fixedSeeds ((k+1)+(k+1)) n (introduce x u))
  | .drop x c =>
    .one (description n m c) (rawInput m (.drop x (openTree c)))
      ((keys m (openTree c)).map fun u => fixedSeeds ((k+1)+(k+1)) n (forget x u))
  | .edge x y p c =>
    .one (description n m c) (rawInput m (.edge x y false true 0 (openTree c)))
      ((keys m (openTree c)).map (edgeSeeds n m (orient k p.1 p.2).value x y))
  | .join l r =>
    .two (description n m l) (description n m r) (rawInput m (.join (openTree l) (openTree r)))
      ((keys m (openTree l)).map fun u =>
        (keys m (openTree r)).map fun v => fixedSeeds ((k+1)+(k+1)) n (Program.join u v))

theorem start_layer (b w n m : ℕ) :
    startGroup b w n m = layer m (.empty : Tree b)
      (fixedSeeds w n (m := m) [(key (initial b),0,1)]) := rfl

theorem groups_spec (n m : ℕ) (o : Outline b k) :
    produceGroups n m o =
      ⟨keys m (openTree o),description n m o,
        total (localCost m) (openTree o) + (pairs o).length * (12*(k+1)),
        total (localVisits (base m : Word m)) (openTree o)⟩ := by
  induction o with
  | leaf =>
    simp only [produceGroups,start_layer,closeNode,layer,distinct_raw,raw_payloads,
      openTree,description,total,pairs,List.length_nil,zero_mul,add_zero,zero_add] <;> rfl
  | add x c ih =>
    simp only [produceGroups,ih,add_layer,closeNode,layer,distinct_raw,raw_payloads,
      openTree,description,total,pairs]
    <;> congr 1 <;> omega
  | drop x c ih =>
    simp only [produceGroups,ih,drop_layer,closeNode,layer,distinct_raw,raw_payloads,
      openTree,description,total,pairs]
    <;> congr 1 <;> omega
  | edge x y p c ih =>
    simp only [produceGroups,ih,edge_layer,closeNode,layer,distinct_raw,raw_payloads,
      openTree,description,total,pairs,List.length_cons,Nat.succ_mul,orient_gates]
    <;> congr 1 <;> omega
  | join l r il ir =>
    simp only [produceGroups,il,ir,join_layer,closeNode,layer,distinct_raw,raw_payloads,
      openTree,description,total,pairs,List.length_append,add_mul]
    <;> congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.start_layer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.groups_spec
