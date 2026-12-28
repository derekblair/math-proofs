import URMForestFrameInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open URMTreewidth Linker Linker.Producer Sequential

/-- A depth condition on the generated description, independent of
the dense records. Arbitrary truncated inputs need not satisfy it. -/
def enoughDepth (t B N q m : ℕ) (xs : List Bool) :=
  let c := readOutline t (Nat.log 2 q) N (slotInput t N q xs).1
  Template.depth (description (Nat.log 2 m + 1 + B) m c.value) ≤ N

/-- The bounded observation uses the node count. Height alone need
not bound the number of loop transitions on a branching input. -/
def enoughNodes (t B N q m : ℕ) (xs : List Bool) :=
  let c := readOutline t (Nat.log 2 q) N (slotInput t N q xs).1
  Stream.Returns.nodes (description (Nat.log 2 m + 1 + B) m c.value) ≤ N

theorem framedRead_eq (t B N q m : ℕ) (xs : List Bool) (le : enoughNodes t B N q m xs) :
    let w := wordRead t B N q m xs
    let tree := decoded t N (Nat.log 2 q) xs
    let o := (readOutline t (Nat.log 2 q) N (slotInput t N q xs).1).value
    let H := Stream.Frames.headers (description (Nat.log 2 m + 1 + B) m o)
    let D := total (fun _ => 1) tree
    framedRead t B N q m xs =
      ⟨w.value,w.gates+total (TableTape.Raw.nodeCost m) tree,w.traffic+4*H+8*D,
        w.control+total (TableTape.Raw.nodeTests m) tree+H+2*D⟩ := by
  let c := readOutline t (Nat.log 2 q) N (slotInput t N q xs).1
  have h := framedAt_eq t B N q m (Nat.log 2 q) c le
  dsimp only [c] at h
  simp only [framedRead,wordRead,h] <;> rfl

theorem framedRead_bound (t B N q m : ℕ) (xs : List Bool) (le : enoughNodes t B N q m xs) :
    let b := t+1
    let z := framedRead t B N q m xs
    let p := z.value.result.value
    let D := total (fun _ => 1) (decoded t N (Nat.log 2 q) xs)
    let slots := D * TableTape.layerLimit b
    z.gates ≤ p.visits * (visitLimit b + framedLimit b) +
      TableTape.widthLimit b * (D * 2^(attemptBits b+attemptBits b)) ∧
    z.traffic ≤ p.visits * CodeGen.trafficLimit b + slots * TableTape.transfers b +
      (16*D + 24*p.visits) ∧
    z.control ≤ p.visits * 7 + slots * TableTape.insertTests b + p.transfers :=
  framedAt_bound t B N q m (Nat.log 2 q) (readOutline t (Nat.log 2 q) N (slotInput t N q xs).1) le

variable {V : Type} [LinearOrder V] [Fintype V]

def framedPrepare (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  framedRead t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

variable {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem named_depth (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (tail : List Bool) :
    enoughDepth t B td.nodeCount (Fintype.card V) td.introEdges.card
      (Allocation.namedInput B td a Q D ++ tail) := by
  have d : Nat.log 2 (Fintype.card V) = Dense.vertexLog V := rfl
  simp only [enoughDepth,slotInput,d,Allocation.namedInput,List.append_assoc,Allocation.read_named,
    Allocation.translate_root valid,emit_spec,read_root]
  rw [root,description_eq]
  exact Template.depth_bound (Dense.edgeCode V) _ _ td (fun _ => (0 : Fin (t+1)))

theorem prepare_depth (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    enoughDepth t B td.nodeCount (Fintype.card V) td.introEdges.card
      (Allocation.namedInput B td a Q D) := by
  simpa only [List.append_nil] using named_depth valid B a Q D []

theorem named_nodes (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (tail : List Bool) :
    enoughNodes t B td.nodeCount (Fintype.card V) td.introEdges.card
      (Allocation.namedInput B td a Q D ++ tail) := by
  have d : Nat.log 2 (Fintype.card V) = Dense.vertexLog V := rfl
  simp only [enoughNodes,Stream.Returns.description_nodes,slotInput,d,Allocation.namedInput,
    List.append_assoc,Allocation.read_named,Allocation.translate_root valid,emit_spec,read_root]
  rw [root,tree_eq,schedule_nodes] <;> exact le_rfl

theorem prepare_nodes (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    enoughNodes t B td.nodeCount (Fintype.card V) td.introEdges.card
      (Allocation.namedInput B td a Q D) := by
  simpa only [List.append_nil] using named_nodes valid B a Q D []

theorem framedPrepare_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    (framedPrepare t B td a Q D).value = Allocation.prepare t B td a Q D := by
  rw [framedPrepare,framedRead_eq _ _ _ _ _ _ (prepare_nodes valid B a Q D)]
  exact wordPrepare_eq t B td a Q D

theorem framedPrepare_bounds (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    let b := t+1
    let z := framedPrepare t B td a Q D
    let p := z.value.result.value
    let slots := td.nodeCount * TableTape.layerLimit b
    z.gates ≤ p.visits * (visitLimit b + framedLimit b) +
      TableTape.widthLimit b * (td.nodeCount * 2^(attemptBits b+attemptBits b)) ∧
    z.traffic ≤ p.visits * CodeGen.trafficLimit b + slots * TableTape.transfers b +
      (16*td.nodeCount + 24*p.visits) ∧
    z.control ≤ p.visits * 7 + slots * TableTape.insertTests b + p.transfers := by
  simpa only [framedPrepare,decoded_nodes valid B a Q D] using
    framedRead_bound _ _ _ _ _ _ (prepare_nodes valid B a Q D)

/-- Add the two description transfers to all measured decisions.
Framing uses one length. Carries, list pops and returns share the other. -/
theorem framedPrepare_total (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    let z := framedPrepare t B td a Q D
    let p := z.value.result.value
    z.control + p.transfers ≤ p.visits * 7 +
      td.nodeCount * TableTape.layerLimit (t+1) * TableTape.insertTests (t+1) +
      4 * Template.readLimit t B td := by
  have transfers : (framedPrepare t B td a Q D).value.result.value.transfers =
      (Template.tape (Template.source t B td)).length +
      (Template.tape (Template.source t B td)).length := by
    rw [framedPrepare_eq valid,← Forest.prepare_eq t B td a Q D]
    exact (Stream.prepare_tests valid B a Q D).2.2
  have combine {x y r l u : ℕ} (h : x ≤ y+r) (e : r = l+l) (b : l ≤ u) :
      x+r ≤ y+4*u := by omega
  exact combine (framedPrepare_bounds valid B a Q D).2.2 transfers (Template.source_length t B td)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.framedRead_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.framedRead_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.named_depth
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.prepare_depth
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.named_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.prepare_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.framedPrepare_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.framedPrepare_bounds
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.framedPrepare_total
