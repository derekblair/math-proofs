import URMDecisionBankRun
import URMHeaderTagLink
import URMTagClockBounds

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Memory.Frame (marks)
open Linker.Allocation.Preorder
open Spool.Direct

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def tagWalk (t B q m : ℕ) (x : Header.Tape t q)
    (h u g bs : List Bool) (k : Bus (m+1)) (a : Request) :
    Option (Machine m × ℕ × ℕ) :=
  match Header.tagLink t B q m x h u g with
  | none => none
  | some z =>
    let s := z.1.1.previous.result.program.value
    let r := Sieve.run (.send bs s k a) 1 0
    some (r.1,r.2.1+2*z.2.1,r.2.2+(linkedFees z.1+z.2.2))

theorem tag_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card)
    (f h u g : List Bool) :
    let m := td.introEdges.card
    let q := Fintype.card V
    let xs := Allocation.namedInput B td a Q D
    let x := Header.pack t q xs f
    tagWalk t B q m x h u g (marks B) k (request v) =
      (bankWalk t B q m x h u g (marks B) k (request v)).map
        (fun z => (z.1,z.2.1,z.2.2+Header.tagFee q)) := by
  simp only [tagWalk,bankWalk,Header.tagLink_named valid B a Q D,
    Header.bankLink_named valid B a Q D,Option.map,add_assoc]

def tagRoom (B : ℕ) (td : NiceTD V) :=
  let m := td.introEdges.card
  let H := (allPairs V).card
  EdgeTape.TagClock.resident (vertexLog V+1) (Nat.log 2 m+1+B) m (H-m) H

theorem tag_bounds (d t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (hd : 3 ≤ d) :
    let L := (Allocation.namedInput B td a Q D).length
    let K := ceiling d t (L+B+2)
    L ≤ K → Header.bankCharge t B td+Header.tagFee (Fintype.card V) ≤ 19*K+23 ∧
      tagRoom B td ≤ 2*K ∧ 4 ≤ K := by
  intro L K size
  let R := L+B+2
  have pos : 2 ≤ R := by unfold R; omega
  have lo := Nat.le_mul_of_pos_right R (show 0 < R by omega)
  have hi := Nat.le_mul_of_pos_right (R*R) (show 0 < R by omega)
  have cap : 64*(R*R*R) ≤ K := cube_le d t R hd pos
  have fit := Header.edge_dimensions t B td a Q D
  have diag := vertices_lower V
  have log : vertexLog V ≤ Fintype.card V := Nat.log_le_self 2 _
  obtain ⟨work,extra⟩ := EdgeTape.TagClock.square (vertexLog V+1)
    (Fintype.card V) (allPairs V).card R (by unfold R L; omega) (by unfold R L; omega)
  obtain ⟨paid,mem⟩ := bank_bounds d t B td a Q D hd size
  have trade := EdgeTape.TagClock.trade (vertexLog V+1) (Nat.log 2 td.introEdges.card+1+B)
    td.introEdges.card ((allPairs V).card-td.introEdges.card) (allPairs V).card
  change Header.bankCharge t B td+
    EdgeTape.TagClock.excess (vertexLog V+1) (Fintype.card V) (EdgeTape.TagClock.count (Fintype.card V))
    ≤ 19*K+23 ∧ tagRoom B td ≤ 2*K ∧ 4 ≤ K
  rw [EdgeTape.TagClock.count_named V]
  unfold bankRoom at mem
  unfold tagRoom
  refine ⟨?_,?_,?_⟩ <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.tag_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.tag_bounds
