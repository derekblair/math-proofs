import URMReverseBankPeak
import URMDecisionBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Memory.Frame (marks)
open Linker.Allocation.Preorder
open Spool.Direct

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- Keep the two projection certificates and the metered
run together. Reference columns occur only in the specification of
the tag path and the spent dense bits. -/
def BankRun (degree t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card) (y : Account) (j : ℕ) : Prop :=
  let m := td.introEdges.card
  let N := td.nodeCount
  let q := Fintype.card V
  let xs := Allocation.namedInput B td a Q D
  let ps := Producer.pairs (Producer.root t td)
  let E := (Allocation.Preorder.Endpoints.stream ps).length
  let p := Header.bankCharge t B td
  let H := (allPairs V).card
  let n := Nat.log 2 m+1+B
  let d := vertexLog V+1
  let cap := ceiling degree t (xs.length+B+2)
  EdgeTape.ReverseBank.Fits (d+d) n m (H-m) H
      (EdgeTape.words (Producer.pairTags d q).value) (Producer.denseBits n a Q D) ∧
    EdgeTape.ReverseBank.Peak (d+vertexLog V) n m (H-m) H
      (Producer.pairTags d q).value (Producer.denseBits n a Q D)
      (orientList (vertexLog V) ps).value ∧
    Header.NodeClock.Checked N ∧
    EdgeTape.Cuts (w := vertexLog V+1+vertexLog V) (orientList (vertexLog V) ps).value ∧
    (EdgeTape.batch ps).value.length = E ∧
    ∀ (f h u g : List Bool),
      let x := Header.pack t q xs f
      let start := Header.start x h u
      (Header.edgeScan t B q m start.1 start.2.1 g).2 = Header.edgeFile N ps ∧
      (∃ w, headerWalk t B N q m x h u g (marks B) k (request v) =
          some (.halt y,j+2*N,w) ∧
        bankWalk t B q m x h u g (marks B) k (request v) =
          some (.halt y,j+2*N,w+p) ∧ w+p+(j+2*N) ≤ cap) ∧
      ∀ (c : Tree (t+1)) (i l r s z a₁ p₁ b : ℕ),
        Allocation.overheadCost t td + (t+1) +
          headerSpace t B N q m xs f h u g c i l r s z a₁ p₁ b + streamRoom N q E + bankRoom B td ≤
            cap+2*f.length+h.length+u.length+g.length

theorem bank_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (j d degree : ℕ) (hd : 3 ≤ d) (le : d+3 ≤ degree) :
    let m := td.introEdges.card
    let q := Fintype.card V
    let xs := Allocation.namedInput B td a Q D
    let p := (Handoff.named t B td a Q D).1.previous.result
    let y := receive t B td.nodeCount q m xs (marks B) k (request v)
    let x := Machine.build t B td.nodeCount q m xs (marks B) k (request v)
    let K := ceiling d t (xs.length+B+2)
    Sieve.run x 0 0 = (.halt y,j,y.receipt.transfer+y.total+
      Sieve.session (Nat.log 2 m+1+B) p.guard p.program.value) →
    xs.length+CodeGen.Roster.Resident.reserve (t+1) td.nodeCount 0 ≤ K →
    Allocation.Preorder.files (t+1) (vertexLog V+1) td.nodeCount ≤ K →
    y.charge (earlier t B td a Q D k v)+j ≤ K →
    BankRun degree t B td a Q D k v y j := by
  intro m q xs p y x K halt space files bill
  have old : earlier t B td a Q D k v ≤ K := by unfold Account.charge at bill; omega
  have size : xs.length ≤ K := (Nat.le_add_right _ _).trans space
  have bound : 511*K+38 ≤ ceiling degree t (xs.length+B+2) :=
    (three_degrees d t (xs.length+B+2) (by omega)).trans
      (JobTape.ceiling_mono le (by omega))
  have large : 4 ≤ K := by
    have h := cube_le d t (xs.length+B+2) hd (by omega)
    have lo : 1 ≤ (xs.length+B+2)*(xs.length+B+2)*(xs.length+B+2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ xs.length+B+2 by omega)
        (show 1 ≤ xs.length+B+2 by omega)) (show 1 ≤ xs.length+B+2 by omega)
    unfold K
    omega
  obtain ⟨fee,mem⟩ := bank_bounds d t B td a Q D hd size
  unfold BankRun
  dsimp only
  refine ⟨?_,?_,Header.NodeClock.checked _,EdgeTape.cuts (w := vertexLog V+1+vertexLog V) _,
    EdgeTape.batch_length _,?_⟩
  · let n := Nat.log 2 m+1+B
    have z := EdgeTape.ReverseBank.fits (w := vertexLog V+1+vertexLog V)
      m ((allPairs V).card-m) (inputRows (edgeCode V) n a Q D)
    obtain ⟨ts,data,len⟩ := EdgeTape.ReverseBank.input_columns n a Q D
    rw [EdgeTape.ReverseBank.names,ts,data,len] at z
    exact z
  · let n := Nat.log 2 m+1+B
    let ps := Producer.pairs (Producer.root t td)
    have z := EdgeTape.ReverseBank.peak (w := vertexLog V+1+vertexLog V)
      m ((allPairs V).card-m) (inputRows (edgeCode V) n a Q D) (orientList (vertexLog V) ps).value
    obtain ⟨ts,data,len⟩ := EdgeTape.ReverseBank.input_columns n a Q D
    rw [ts,data,len] at z
    exact z
  intro f h u g
  refine ⟨?_,?_,?_⟩
  · simp only [Header.start_eq,Header.edgeScan_named]
  · obtain ⟨w,out,paid⟩ := header_price valid B a Q D k v j K halt size files bill f h u g
    have link := bank_eq valid B a Q D k v f h u g
    simp only [out,Option.map] at link
    refine ⟨w,out,link,?_⟩
    dsimp only [K,xs] at paid fee bound large
    omega
  · intro c i l r s z a₁ p₁ b
    have storage := header_space valid B a Q D k v d old space files f h u g c i l r s z a₁ p₁ b
    have room := streamRoom_le t B td a Q D
    dsimp only [K,xs] at bound size large mem
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.bank_named
