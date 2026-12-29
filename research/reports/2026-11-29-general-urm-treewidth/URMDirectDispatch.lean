import URMDirectReturn
import URMDirectStack
import URMDirectInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
open URMTreewidth Linker Linker.Producer Dense CodeGen.Roster

def dispatch (t B N q m : ℕ) (x : InputTape t) (i : ℕ) :=
  let y := Slots.splitInput x.val
  let h := clocks x
  let k := Nat.log 2 q
  let n := Nat.log 2 m+1+B
  let s := slotInput t N q y.1.source.live
  let z := idle (t := t) (k := k) m ⟨[false],2⟩
    ⟨y.1.first.live,h.2.1⟩ ⟨y.1.second.live,h.2.2⟩ [] 0
  (run (writer ⟨y.1.param,h.1⟩ n k m) i (boot (Sequential.Serial.Memory.Frame.marks (k+1)) s.1 z),y.2.2+s.2)

/-- Use only the actual return data for the dense reader, the
endpoint order, archive release and the six linker counters. -/
def execute (t B N q m : ℕ) (x : InputTape t) : Option ((IndexTape.Ready m × ℕ) × ℕ) :=
  let y := dispatch t B N q m x (2*N)
  match y.1.pc,y.1.user.current with
  | .done,some u =>
    let n := Nat.log 2 m+1+B
    let ds := readDense (Nat.log 2 q+1) q n y.1.input
    let g := ds.value.value.length - m
    let w := release y.1.user.archive []
    let z := Handoff.link t N g m (pairs u.label) ds.value.value w.out
    let r := z.1
    some ((⟨⟨⟨r.previous.1,g,ds.rest,w.cost⟩,r.previous.2.1,r.previous.2.2⟩,
      r.jobs,r.tables,r.terminal⟩,z.2),y.2+y.1.user.work+y.1.work)
  | _,_ => none

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem slotted_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    slotInput t td.nodeCount (Fintype.card V) (Allocation.namedInput B td a Q D) =
      (input t B td a Q D,Allocation.overheadCost t td) := by
  have d : Nat.log 2 (Fintype.card V) = vertexLog V := rfl
  simp only [slotInput,d,Allocation.namedInput,Allocation.read_named,
    Allocation.translate_root valid,Allocation.translate_gates,Sequential.emit_spec,
    input,Allocation.overheadCost] <;> rfl

theorem root_count (t : ℕ) (td : NiceTD V) :
    total (fun _ => 1) (openTree (root t td)) = td.nodeCount := by
  rw [root,tree_eq]
  exact schedule_nodes (unrestricted V) td (fun _ => (0 : Fin (t+1)))

theorem body (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V))
    (f : List Bool) (i : ℕ) :
    let xs := Allocation.namedInput B td a Q D
    let k := vertexLog V
    let m := td.introEdges.card
    let n := Nat.log 2 m+1+B
    let c : Clock (t+1) := ⟨Sequential.Serial.Memory.Frame.marks (t+1),rfl⟩
    dispatch t B td.nodeCount (Fintype.card V) m (prefixed t xs f) i =
      (run (writer (parameter t) n k m) i (boot (Sequential.Serial.Memory.Frame.marks (k+1)) (input t B td a Q D)
        (idle m ⟨[false],2⟩ c c [] 0)),10*(t+1)+Allocation.overheadCost t td) := by
  intro xs k m n c
  let y := Slots.splitInput (prefixed t xs f).val
  have h := clocks (prefixed t xs f)
  have par : (⟨y.1.param,h.1⟩ : Param (t+1)) = parameter t := by
    apply Subtype.ext
    simp only [y,prefixed,Slots.split_eq,Slots.ready,parameter]
  have src : y.1.source.live = xs := by simp only [y,prefixed,Slots.split_eq,Slots.ready]
  have fee : y.2.2 = 10*(t+1) := by simp only [y,prefixed,Slots.split_eq]
  have start := slotted_named valid B a Q D
  change slotInput t td.nodeCount (Fintype.card V) xs = _ at start
  unfold y at par src fee
  have left := clock_eq (⟨y.1.first.live,h.2.1⟩ : Clock (t+1)) c
  have right := clock_eq (⟨y.1.second.live,h.2.2⟩ : Clock (t+1)) c
  unfold y at left right
  simp only [dispatch,src,start,fee,par,left,right] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.slotted_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.root_count
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.body
