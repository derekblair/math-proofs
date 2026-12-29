import URMDecisionStreamed

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Memory.Frame (marks)
open Linker.Allocation.Preorder
open Spool.Direct

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- The endpoints in the certificate are reference data only.
The running machine takes a single file, dirty sides and a query.
B, q, t and m are still typed dimensions. -/
def StreamRun (degree t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card) (y : Account) (j : ℕ) : Prop :=
  let m := td.introEdges.card
  let N := td.nodeCount
  let q := Fintype.card V
  let xs := Allocation.namedInput B td a Q D
  let ps := Producer.pairs (Producer.root t td)
  let E := (Allocation.Preorder.Endpoints.stream ps).length
  let p := Header.edgeCharge N (allPairs V).card ps
  let cap := ceiling degree t (xs.length+B+2)
  Header.NodeClock.Checked N ∧
    EdgeTape.Cuts (w := vertexLog V+1+vertexLog V) (orientList (vertexLog V) ps).value ∧
    (EdgeTape.batch ps).value.length = E ∧
    ∀ (f h u g : List Bool),
      let x := Header.pack t q xs f
      let start := Header.start x h u
      (Header.edgeScan t B q m start.1 start.2.1 g).2 = Header.edgeFile N ps ∧
      (∃ w, headerWalk t B N q m x h u g (marks B) k (request v) =
          some (.halt y,j+2*N,w) ∧
        streamedWalk t B q m x h u g (marks B) k (request v) =
          some (.halt y,j+2*N,w+p) ∧ w+p+(j+2*N) ≤ cap) ∧
      ∀ (c : Tree (t+1)) (i l r s z a₁ p₁ b : ℕ),
        Allocation.overheadCost t td + (t+1) +
          headerSpace t B N q m xs f h u g c i l r s z a₁ p₁ b + streamRoom N q E ≤
            cap+2*f.length+h.length+u.length+g.length

theorem streamed_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (j d degree : ℕ) (hd : 2 ≤ d) (le : d+3 ≤ degree) :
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
    StreamRun degree t B td a Q D k v y j := by
  intro m q xs p y x K halt space files bill
  have old : earlier t B td a Q D k v ≤ K := by unfold Account.charge at bill; omega
  have size : xs.length ≤ K := (Nat.le_add_right _ _).trans space
  have sq : xs.length*xs.length ≤ K := square_le d t xs.length B hd
  have bound : 511*K+38 ≤ ceiling degree t (xs.length+B+2) :=
    (three_degrees d t (xs.length+B+2) (by omega)).trans
      (JobTape.ceiling_mono le (by omega))
  have large : 4 ≤ K := by
    have h := Nat.pow_le_pow_right (show 0 < xs.length+B+2 by omega) hd
    have a : 4 ≤ (xs.length+B+2)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (show 2 ≤ xs.length+B+2 by omega) (show 2 ≤ xs.length+B+2 by omega)
    exact (a.trans h).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) _))
  let ps := Producer.pairs (Producer.root t td)
  have fee := Header.edgeCharge_le ps (Header.edge_dimensions t B td a Q D) size sq
  unfold StreamRun
  dsimp only
  refine ⟨Header.NodeClock.checked _,EdgeTape.cuts (w := vertexLog V+1+vertexLog V) _,
    EdgeTape.batch_length _,?_⟩
  intro f h u g
  refine ⟨?_,?_,?_⟩
  · simp only [Header.start_eq,Header.edgeScan_named]
  · obtain ⟨w,out,paid⟩ := header_price valid B a Q D k v j K halt size files bill f h u g
    have link := streamed_eq valid B a Q D k v f h u g
    simp only [out,Option.map] at link
    refine ⟨w,out,link,?_⟩
    dsimp only [K,ps,xs] at paid fee bound large
    omega
  · intro c i l r s z a₁ p₁ b
    have storage := header_space valid B a Q D k v d old space files f h u g c i l r s z a₁ p₁ b
    have room := streamRoom_le t B td a Q D
    dsimp only [K,xs] at bound size large
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.streamed_named
