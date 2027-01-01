import URMDecisionStreamRun
import URMHeaderBankLink
import URMReverseBankBounds

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Linker.Allocation.Preorder Spool.Direct
open Memory.Frame (marks)

/-- The supplied file is the only source of dense payload bits.
The generated tags are still a grouped circuit port. -/
def bankWalk (t B q m : ℕ) (x : Header.Tape t q)
    (h u g bs : List Bool) (k : Bus (m+1)) (a : Request) :
    Option (Machine m × ℕ × ℕ) :=
  match Header.bankLink t B q m x h u g with
  | none => none
  | some z =>
    let s := z.1.1.previous.result.program.value
    let r := Sieve.run (.send bs s k a) 1 0
    some (r.1,r.2.1+2*z.2.1,r.2.2+(linkedFees z.1+z.2.2))

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem bank_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card)
    (f h u g : List Bool) :
    let m := td.introEdges.card
    let q := Fintype.card V
    let xs := Allocation.namedInput B td a Q D
    let x := Header.pack t q xs f
    bankWalk t B q m x h u g (marks B) k (request v) =
      (headerWalk t B td.nodeCount q m x h u g (marks B) k (request v)).map
        (fun z => (z.1,z.2.1,z.2.2+Header.bankCharge t B td)) := by
  simp only [bankWalk,headerWalk,Header.bankLink_named valid B a Q D,
    Header.linked_named valid B a Q D,Option.map,add_assoc]

theorem cube_le (d t R : ℕ) (hd : 3 ≤ d) (base : 2 ≤ R) :
    64*(R*R*R) ≤ ceiling d t R := by
  have exp := Nat.mul_le_mul
    (Nat.mul_le_mul (show 6 ≤ d+270 by omega) (show 1 ≤ t+1 by omega))
    (show 1 ≤ Nat.log 2 (t+2)+1 by omega)
  have p : R*R*R ≤ R^d := by
    rw [show R*R*R = R^3 by ring]
    exact Nat.pow_le_pow_right (show 0 < R by omega) hd
  rw [mul_comm 64]
  exact Nat.mul_le_mul p (Nat.pow_le_pow_right (by decide : 0 < 2) exp)

def bankRoom (B : ℕ) (td : NiceTD V) :=
  let m := td.introEdges.card
  let H := (allPairs V).card
  let v := vertexLog V+1
  EdgeTape.ReverseBank.room (v+v) (Nat.log 2 m+1+B) m (H-m) H

theorem bank_bounds (d t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (hd : 3 ≤ d) :
    let L := (Allocation.namedInput B td a Q D).length
    let K := ceiling d t (L+B+2)
    L ≤ K → Header.bankCharge t B td ≤ 18*K+23 ∧ bankRoom B td ≤ K := by
  intro L K size
  have dims := dimensions_le B td a Q D
  have fit := Header.edge_dimensions t B td a Q D
  have edge := Header.edgeCharge_le (Producer.pairs (Producer.root t td)) fit size
    (square_le d t L B (by omega))
  have cap : 64*((L+B+2)*(L+B+2)*(L+B+2)) ≤ K := cube_le d t _ hd (by omega)
  have logq : vertexLog V ≤ Fintype.card V := Nat.log_le_self 2 _
  have logm := Nat.log_le_self 2 td.introEdges.card
  have bound := EdgeTape.ReverseBank.cubic (vertexLog V) (Fintype.card V)
    (Nat.log 2 td.introEdges.card+1+B) td.introEdges.card (allPairs V).card (L+B+2)
    (by omega) (by unfold L; omega) (by unfold L; omega) (by unfold L; omega)
    (by unfold L; omega) (by unfold L; omega)
  refine ⟨?_,bound.2.trans cap⟩
  have bank := bound.1.trans cap
  unfold Header.bankCharge
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.bank_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.cube_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.bank_bounds
