import URMProducerDense

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open URMTreewidth Dense Sequential Template

structure Prepared (m : ℕ) where
  program : Output (Streams m)
  guard : ℕ
  gates : ℕ
  transfers : ℕ
  visits : ℕ

/-- Write and read the temporary description once each. Pay for
orientation both in action creation and in the input layout. -/
def readAt (t B N q m k : ℕ) (xs : List Bool) : Readout (Prepared m) :=
  let n := Nat.log 2 m + 1 + B
  let c := readOutline t k N xs
  let d := readDense (k+1) q n c.rest
  let g := d.value.value.length - m
  let a := produceGroups n m c.value
  let w := emit [] (tape a.data)
  let z := consume t N g m (pairs c.value) d.value.value w.1
  ⟨⟨z.value,g,a.gates+d.value.gates,w.2+z.reads,a.visits⟩,d.rest,c.reads+d.reads⟩

/-- The only non-dimension input is a list of bits. -/
def readProgram (t B N q m : ℕ) (xs : List Bool) : Readout (Prepared m) :=
  readAt t B N q m (Nat.log 2 q) xs

variable {V : Type} [LinearOrder V] [Fintype V]

def root (t : ℕ) (td : NiceTD V) :=
  outline td (fun _ => (0 : Fin (t+1)))

def input (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  let n := Nat.log 2 td.introEdges.card + 1 + B
  outlineBits (root t td) ++ denseBits n a Q D

def prepareInput (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  readProgram t B td.nodeCount (Fintype.card V) td.introEdges.card (input t B td a Q D)

theorem read_root (t : ℕ) (td : NiceTD V) (tail : List Bool) :
    readOutline t (vertexLog V) td.nodeCount (outlineBits (root t td) ++ tail) =
      ⟨root t td,tail,(outlineBits (root t td)).length⟩ :=
  read_outline _ _ (height_bound td (fun _ => (0 : Fin (t+1)))) tail

theorem root_script (t B : ℕ) (td : NiceTD V) :
    let m := td.introEdges.card
    (produceGroups (Nat.log 2 m + 1 + B) m (root t td)).data = source t B td := by
  simp only [root,schedule_spec,source]

theorem root_pairs (t : ℕ) (td : NiceTD V) :
    pairs (root t td) = (endpoints td).map twoWords :=
  pairs_eq td (fun _ => (0 : Fin (t+1)))

/-- Compare with the entire previous replay, including the temporary
description length. Extra input after the dense records is untouched. -/
theorem run_spec (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (tail : List Bool) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let p := produceGroups n m (root t td)
    let s := (tape (source t B td)).length
    readProgram t B td.nodeCount (Fintype.card V) m (input t B td a Q D ++ tail) =
      ⟨⟨linked t B td a Q D,(outside td.introEdges).card,
        p.gates+Fintype.card V * (5*(vertexLog V+1)),s+s,p.visits⟩,
        tail,(input t B td a Q D).length⟩ := by
  have prev := replay_spec t B td a Q D
  unfold replay at prev
  change readAt t B td.nodeCount (Fintype.card V) td.introEdges.card (vertexLog V)
    (input t B td a Q D ++ tail) = _
  simp only [readAt,input,List.append_assoc,read_root,root_pairs,root_script,emit_spec,
    List.append_nil,read_dense,guard_length,prev,List.length_append] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.read_root
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.root_script
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.root_pairs
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.run_spec
