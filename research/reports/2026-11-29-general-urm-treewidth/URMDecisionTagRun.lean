import URMDecisionControllerBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Memory.Frame (marks)
open Linker.Allocation.Preorder
open Spool.Direct

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- Couple the metered header-driven tag pass to the bank walk.
Both arrivals and the storage observations use the same named input. -/
def TagRun (degree t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card) (y : Account) (j : ℕ) : Prop :=
  let m := td.introEdges.card
  let N := td.nodeCount
  let q := Fintype.card V
  let xs := Allocation.namedInput B td a Q D
  let ps := Producer.pairs (Producer.root t td)
  let E := (Endpoints.stream ps).length
  let cap := ceiling degree t (xs.length+B+2)
  EdgeTape.TagClock.AdderRoom (vertexLog V+1) ∧
    ∀ (f h u g : List Bool),
      let x := Header.pack t q xs f
      TagPeak t B td a Q D (Header.start x h u).2.1 ∧
      SharedBank t B td a Q D f h u g ∧
      ControllerBank t B td a Q D f h u g (cap+f.length+h.length+u.length+g.length) ∧
      sharedSpace t B td a Q D f h u g ≤ cap+f.length+h.length+u.length+g.length ∧
      (∃ w, bankWalk t B q m x h u g (marks B) k (request v) =
          some (.halt y,j+2*N,w) ∧
        tagWalk t B q m x h u g (marks B) k (request v) =
          some (.halt y,j+2*N,w+Header.tagFee q) ∧ w+Header.tagFee q+(j+2*N) ≤ cap ∧
        ∃ z, tapeWalk t B q m x h u g (marks B) k (request v) =
          some (.halt y,j+2*N,z) ∧ z+Header.tapeSaving q = w+Header.tagFee q ∧
          z+(j+2*N) ≤ cap) ∧
      ∀ (c : Tree (t+1)) (i l r s z a₁ p₁ b : ℕ),
        Allocation.overheadCost t td + (t+1) +
          headerSpace t B N q m xs f h u g c i l r s z a₁ p₁ b + streamRoom N q E + tagRoom B td ≤
            cap+2*f.length+h.length+u.length+g.length

theorem tag_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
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
    TagRun degree t B td a Q D k v y j := by
  intro m q xs p y x K halt space files bill
  have old : earlier t B td a Q D k v ≤ K := by unfold Account.charge at bill; omega
  have size : xs.length ≤ K := (Nat.le_add_right _ _).trans space
  have bound : 511*K+38 ≤ ceiling degree t (xs.length+B+2) :=
    (three_degrees d t (xs.length+B+2) (by omega)).trans
      (JobTape.ceiling_mono le (by omega))
  obtain ⟨fee,mem,large⟩ := tag_bounds d t B td a Q D hd size
  unfold TagRun
  dsimp only
  refine ⟨EdgeTape.TagClock.adder_room _,?_⟩
  intro f h u g
  have input : xs.length+(t+1) ≤ K := by unfold CodeGen.Roster.Resident.reserve at space; omega
  have alloc := (allocation_le valid B a Q D k v).trans old
  refine ⟨tag_peak t B td a Q D f h u,shared_bank valid B a Q D f h u g,?_,?_,?_,?_⟩
  · apply controller_bank valid B a Q D f h u g K _ input alloc files mem
    dsimp only [K,xs] at bound ⊢
    omega
  · have joint := shared_space valid B a Q D f h u g K input alloc files mem
    dsimp only [K,xs] at bound joint
    omega
  · obtain ⟨w,out,paid⟩ := header_price valid B a Q D k v j K halt size files bill f h u g
    have bank := bank_eq valid B a Q D k v f h u g
    simp only [out,Option.map] at bank
    have tags := tag_eq valid B a Q D k v f h u g
    simp only [bank,Option.map] at tags
    have limit : w+Header.bankCharge t B td+Header.tagFee q+(j+2*td.nodeCount) ≤
        ceiling degree t (xs.length+B+2) := by
      dsimp only [K,xs] at bound paid
      dsimp only [q,xs]
      omega
    exact ⟨_,bank,tags,limit,tape_halt t B q m xs f h u g (marks B) k (request v)
      y _ _ _ tags limit⟩
  · intro c i l r s z a₁ p₁ b
    have storage := header_space valid B a Q D k v d old space files f h u g c i l r s z a₁ p₁ b
    have room := streamRoom_le t B td a Q D
    dsimp only [K,xs] at bound size
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.tag_named
