import URMForestInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open Linker.Template KeyBits.Canon
open Linker (Script Seed Buffer assemble)
variable {α : Type} {b w h n m k : ℕ}

def listPrice (cost : α → ℕ) (xs : List α) := xs.length+1+(xs.map cost).sum

theorem list_tests {p : Codec α} (r : Reader p) (cost : α → ℕ)
    (ok : ∀ x tail, (r.get (p.write x ++ tail)).tests = cost x)
    (xs : List α) (tail : List Bool) :
    ((repeated r).get ((series p).write xs ++ tail)).tests = listPrice cost xs :=
  repeated_tests r cost ok xs tail

def rawPrice (xs : List (Payload b)) :=
  listPrice (fun x : Payload b => (x.privateCount+1)+(x.edgeCount+1)) xs

def actionPrice (xs : List (Seed w n m)) := listPrice (fun _ => 2) xs

/-- Count both bits of every arity and action, the unary dimensions
of each payload, and all unary list fields at their own nesting level. -/
def scriptPrice : Script b w n m → ℕ
  | .leaf us xs => rawPrice us + actionPrice xs + 2
  | .one c us xs => scriptPrice c + rawPrice us + listPrice actionPrice xs + 2
  | .two l r us xs =>
    scriptPrice l + scriptPrice r + rawPrice us + listPrice (listPrice actionPrice) xs + 2

theorem linkNode_tests (data : Script b w n m) (fuel : ℕ)
    (le : Linker.Template.depth data ≤ fuel) (tail : List Bool) (buf : Buffer w h n m) :
    (linkNode b fuel (tape data ++ tail) buf).tests = scriptPrice data := by
  have raw := list_tests (rawReader b) (fun x : Payload b => (x.privateCount+1)+(x.edgeCount+1))
    (raw_tests b)
  have seed := list_tests (seedReader w n m) (fun _ => 2) (seed_tests w n m)
  have one := list_tests (repeated (seedReader w n m)) actionPrice seed
  have two := list_tests (repeated (repeated (seedReader w n m))) (listPrice actionPrice) one
  revert fuel le tail buf
  induction data with
  | leaf us xs =>
    intro fuel le tail buf
    cases fuel with
    | zero => simp [Linker.Template.depth] at le
    | succ j =>
      simp only [tape,List.cons_append,List.append_assoc,linkNode,Reader.agrees,
        Codec.correct,raw,seed,scriptPrice] <;> rfl
  | one c us xs ih =>
    intro fuel le tail buf
    cases fuel with
    | zero => simp [Linker.Template.depth] at le
    | succ j =>
      have sub : Linker.Template.depth c ≤ j := Nat.le_of_succ_le_succ le
      simp only [tape,List.cons_append,List.append_assoc,linkNode,linkNode_prefix c j sub,
        ih j sub,Reader.agrees,Codec.correct,raw,one,scriptPrice] <;> rfl
  | two l r us xs il ir =>
    intro fuel le tail buf
    cases fuel with
    | zero => simp [Linker.Template.depth] at le
    | succ j =>
      have sub : max (Linker.Template.depth l) (Linker.Template.depth r) ≤ j :=
        Nat.le_of_succ_le_succ le
      have hl := (le_max_left _ _).trans sub
      have hr := (le_max_right _ _).trans sub
      simp only [tape,List.cons_append,List.append_assoc,linkNode,linkNode_prefix l j hl,
        linkNode_prefix r j hr,il j hl,ir j hr,Reader.agrees,Codec.correct,raw,two,
        scriptPrice] <;> rfl

/-- From the actual producer to the assembled pool. The suffix, read
and write counts and control charge are simultaneous, with no assumption
on the incoming register buffer. -/
theorem round_trip (n m : ℕ) (o : Linker.Producer.Outline b k) (fuel : ℕ)
    (le : Linker.Template.depth (Linker.Producer.description n m o) ≤ fuel)
    (tail : List Bool) (buf : Buffer ((k+1)+(k+1)) h n m) :
    let data := Linker.Producer.description n m o
    let out := (produce n m o).value.script tail
    let r := linkNode b fuel out.1 buf
    r.out = ⟨assemble data buf,tail,out.2⟩ ∧
      r.tests = scriptPrice data ∧ r.tests ≤ out.2 := by
  let data := Linker.Producer.description n m o
  have read := linkNode_prefix data fuel le tail buf
  have small := (linkNode b fuel (tape data ++ tail) buf).small
  rw [read] at small
  simp only [write_eq]
  exact ⟨read,linkNode_tests data fuel le tail buf,small⟩

open URMTreewidth Linker.Producer
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem source_tests (t B : ℕ) (td : NiceTD V) :
    scriptPrice (Linker.Template.source t B td) ≤ readLimit t B td := by
  let data := Linker.Template.source t B td
  let m := td.introEdges.card
  let n := Nat.log 2 m + 1 + B
  let buf := Linker.emptyBuffer ((Dense.vertexLog V+1)+(Dense.vertexLog V+1)) 0 n m
  have le : Linker.Template.depth data ≤ td.nodeCount :=
    depth_bound (Dense.edgeCode V) n m td (fun _ => (0 : Fin (t+1)))
  have small := (linkNode (t+1) td.nodeCount (tape data ++ []) buf).small
  rw [linkNode_tests data td.nodeCount le [] buf,linkNode_prefix data td.nodeCount le [] buf] at small
  exact small.trans (source_length t B td)

/-- On named inputs the exact surcharge is independent of weights
and masks. The supplied node count suffices for both traversals. -/
theorem prepare_tests (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let z := Forest.prepare t B td a Q D
    let a₀ := produce n m (root t td)
    let data := Linker.Template.source t B td
    z.control = a₀.control + scriptPrice data ∧
      z.value.result.value.visits = a₀.value.visits ∧
      z.value.result.value.transfers = (tape data).length + (tape data).length := by
  let m := td.introEdges.card
  let n := Nat.log 2 m + 1 + B
  let data := Linker.Template.source t B td
  have le : Linker.Template.depth data ≤ td.nodeCount :=
    depth_bound (Dense.edgeCode V) n m td (fun _ => (0 : Fin (t+1)))
  have eq : description n m (root t td) = data :=
    description_eq n m td (fun _ => (0 : Fin (t+1)))
  let d := Dense.vertexLog V
  let bits := Linker.Allocation.namedInput B td a Q D
  let c := Linker.Allocation.readTree (d+1) td.nodeCount bits
  let y := Linker.Allocation.translate c.value (Linker.Allocation.blank (t+1) (d+1))
  let z := Forest.slotted t B td.nodeCount (Fintype.card V) m d (Sequential.emit c.rest y.bits).1
  change z.control = (produce n m (root t td)).control + scriptPrice data ∧
    z.value.value.visits = (produce n m (root t td)).value.visits ∧
    z.value.value.transfers = (tape data).length + (tape data).length
  simp only [n,m] at eq
  refine ⟨?_,?_,?_⟩ <;>
    simp only [z,y,c,bits,d,n,m,Linker.Allocation.namedInput,Linker.Allocation.read_named,
      Linker.Allocation.translate_root valid,Sequential.emit_spec,Forest.slotted,Forest.finishSlotted,
      read_root,write_eq,eq,link,linkNode_tests data td.nodeCount le,
      linkNode_prefix data td.nodeCount le]

/-- Charge the actual preparation counters together. Each description
bit gets two transfers and at most one branch, including all stops. -/
theorem prepare_total (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    let z := Forest.prepare t B td a Q D
    let p := z.value.result.value
    z.control + p.transfers ≤ p.visits * 7 +
      td.nodeCount * TableTape.layerLimit (t+1) * TableTape.insertTests (t+1) +
      3 * readLimit t B td := by
  let m := td.introEdges.card
  let n := Nat.log 2 m + 1 + B
  have nodes : total (fun _ => 1) (openTree (root t td)) = td.nodeCount := by
    rw [root,tree_eq]
    exact schedule_nodes (unrestricted V) td (fun _ => (0 : Fin (t+1)))
  have bound := (produce_bound n m (root t td)).2.2
  rw [nodes] at bound
  obtain ⟨tests,visits,traffic⟩ := prepare_tests valid B a Q D
  have combine {u v x y d : ℕ} (h : u ≤ v) (i : x ≤ d) (j : y ≤ d) :
      u+x+(y+y) ≤ v+3*d := by omega
  simp only [tests,visits,traffic]
  exact combine bound (source_tests t B td) (source_length t B td)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.list_tests
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.linkNode_tests
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.round_trip
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.source_tests
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.prepare_tests
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.prepare_total
