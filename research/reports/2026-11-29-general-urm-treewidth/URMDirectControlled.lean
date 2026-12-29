import URMDirectDispatch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
open URMTreewidth Linker Linker.Producer Dense
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def overhead (t : ℕ) (td : NiceTD V) :=
  Allocation.overheadCost t td + (charge (root t td)+10)

theorem overhead_le (t : ℕ) (td : NiceTD V) :
    overhead t td ≤ 20*Allocation.overheadCost t td := by
  have h := charge_le (root t td)
  unfold overhead Allocation.overheadCost
  omega

theorem dispatch_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let m := td.introEdges.card
    let n := Nat.log 2 m+1+B
    let c : Clock (t+1) := ⟨Sequential.Serial.Memory.Frame.marks (t+1),rfl⟩
    let o := root t td
    let p := total (nodeFee (parameter t) m) (openTree o) + delay m (openTree o)
    dispatch t B td.nodeCount (Fintype.card V) m (prefixed t xs f) (2*td.nodeCount) =
      (⟨.done,denseBits n a Q D,[],Sequential.Serial.Memory.Frame.marks (vertexLog V+1),
        readyAt m o (visit n m o ⟨[false],2⟩).archive c c [] p,charge o+10⟩,
        10*(t+1)+Allocation.overheadCost t td) := by
  intro xs m n c o p
  have h := run_outline (writer (parameter t) n (vertexLog V) m) o (denseBits n a Q D)
    (idle m ⟨[false],2⟩ c c [] 0)
  have count : total (fun _ => 1) (openTree o) = td.nodeCount := root_count t td
  rw [count,fold_writer,zero_add] at h
  rw [body valid B a Q D f]
  exact Prod.ext h rfl

/-- Starting at the named input, the new execution obtains the
same linked program, suffix and counters. Its meter includes
allocation and the full dispatch bill in addition. -/
theorem execute_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let m := td.introEdges.card
    let x := prefixed t xs f
    let y := production t B td.nodeCount (Fintype.card V) m x
    execute t B td.nodeCount (Fintype.card V) m x = some (y.1,y.2+overhead t td) := by
  have d : Nat.log 2 (Fintype.card V) = vertexLog V := rfl
  have tree : decoded t td.nodeCount (vertexLog V) (Allocation.namedInput B td a Q D) =
      openTree (root t td) := by
    simp only [decoded,Allocation.namedInput,Allocation.read_named,
      Allocation.translate_root valid,Sequential.emit_spec,read_root]
  simp only [execute,dispatch_named valid B a Q D,readyAt,production_eq,Handoff.readInput,
    slotted_named valid B a Q D,d,input,read_root,Handoff.readAt,generate,tree,overhead]
  <;> congr 1 <;> congr 1 <;> omega

/-- At any dispatch boundary include the stack, remaining input
and clock. Keep both unread data and the stop in the budget. -/
theorem dispatch_room (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f : List Bool) (i : ℕ) :
    let xs := Allocation.namedInput B td a Q D
    let y := dispatch t B td.nodeCount (Fintype.card V) td.introEdges.card (prefixed t xs f) i
    room y.1 ≤ 2+3*(input t B td a Q D).length+(vertexLog V+1) := by
  intro xs y
  unfold y xs
  rw [body valid B a Q D f]
  apply (run_room _ _ _).trans
  simp only [room,boot,List.length_cons,List.length_nil,Sequential.Serial.Memory.Frame.marks,List.length_replicate,le_refl]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.overhead_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.dispatch_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.execute_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.dispatch_room
