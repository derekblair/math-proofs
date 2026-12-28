import URMAttachLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open URMTreewidth Linker Linker.Producer Dense Sequential
open Returns (argWidth nodes)

def readAt (t B N q m k : ℕ) (c : Readout (Outline (t+1) k)) : IndexTape.Ready m × ℕ :=
  let n := Nat.log 2 m + 1 + B
  let d := readDense (k+1) q n c.rest
  let g := d.value.value.length - m
  let w := Spool.generate n m c.value []
  let z := link t N g m (pairs c.value) d.value.value w.out
  let r := z.1
  (⟨⟨⟨r.previous.1,g,d.rest,w.cost⟩,r.previous.2.1,r.previous.2.2⟩,
    r.jobs,r.tables,r.terminal⟩,z.2)

theorem readAt_eq (t B N q m k : ℕ) (c : Readout (Outline (t+1) k)) :
    (readAt t B N q m k c).1 = IndexTape.readAt t B N q m k c := by
  simp only [readAt,link_eq,IndexTape.readAt]

def readInput (t B N q m : ℕ) (xs : List Bool) :=
  let k := Nat.log 2 q
  readAt t B N q m k (readOutline t k N (slotInput t N q xs).1)

theorem read_eq (t B N q m : ℕ) (xs : List Bool) :
    (readInput t B N q m xs).1 = IndexTape.readInput t B N q m xs := by
  simp only [readInput,readAt_eq,IndexTape.readInput]

def scriptSize (t B N q m : ℕ) (xs : List Bool) :=
  let k := Nat.log 2 q
  let o := (readOutline t k N (slotInput t N q xs).1).value
  (Template.tape (description (Nat.log 2 m + 1 + B) m o)).length

theorem read_bound (t B N q m : ℕ) (xs : List Bool) (le : enoughNodes t B N q m xs) :
    let k := Nat.log 2 q
    let n := Nat.log 2 m + 1 + B
    let W := argWidth ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
    let z := readInput t B N q m xs
    z.2 ≤ rate W * scriptSize t B N q m xs + 8*z.1.jobs := by
  let k := Nat.log 2 q
  let n := Nat.log 2 m + 1 + B
  let c := readOutline t k N (slotInput t N q xs).1
  let ds := (readDense (k+1) q n c.rest).value.value
  exact link_bound t N (ds.length-m) m c.value ds le

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def named (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  readInput t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem named_eq (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    (named t B td a Q D).1 = IndexTape.named t B td a Q D :=
  read_eq _ _ _ _ _ _

theorem script_le (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (tail : List Bool) :
    scriptSize t B td.nodeCount (Fintype.card V) td.introEdges.card
      (Allocation.namedInput B td a Q D ++ tail) ≤ Template.readLimit t B td := by
  have d : Nat.log 2 (Fintype.card V) = Dense.vertexLog V := rfl
  simp only [scriptSize,slotInput,d,Allocation.namedInput,List.append_assoc,Allocation.read_named,
    Allocation.translate_root valid,emit_spec,read_root]
  rw [root,description_eq]
  exact Template.source_length t B td

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.readAt_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.read_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.read_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.named_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.script_le
