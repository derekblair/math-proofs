import URMDecisionHeaderDegree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Memory.Frame (marks)

/-- Keep the physical header route, paid dispatch cuts, the
actual halt value and the earlier observations in one statement. -/
def HeaderRun (degree t B N q m cost : ℕ) (xs : List Bool)
    (k : Bus (m+1)) (v : Question m) (y : Account) (j : ℕ) : Prop :=
  let cap := ceiling degree t (xs.length+B+2)
  ∀ (f h u g : List Bool),
    Spool.Direct.Header.Clocks t q xs f h u g ∧
    Spool.Direct.Header.reserved t q xs f h u g ≤ Spool.Direct.Header.files t N q xs f h u g N 0 ∧
    Spool.Direct.Header.Routed t N q xs f h u g ∧
    (∃ w, headerWalk t B N q m (Spool.Direct.Header.pack t q xs f) h u g (marks B) k (request v) =
        some (.halt y,j+2*N,w) ∧ w+(j+2*N) ≤ cap) ∧
    ∀ (c : Tree (t+1)) (i l r s z a p b : ℕ),
      cost + (t+1) + headerSpace t B N q m xs f h u g c i l r s z a p b ≤
        cap+2*f.length+h.length+u.length+g.length

theorem header_named {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (j d degree : ℕ) (le : d+3 ≤ degree) :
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
    HeaderRun degree t B td.nodeCount q m (Allocation.overheadCost t td) xs k v y j := by
  intro m q xs p y x K halt space files bill
  have old : earlier t B td a Q D k v ≤ K := by unfold Account.charge at bill; omega
  have bound := (three_degrees d t (xs.length+B+2) (by omega)).trans
    (JobTape.ceiling_mono le (by omega))
  unfold HeaderRun
  intro cap f h u g
  obtain ⟨w,out,paid⟩ := header_price valid B a Q D k v j K halt
    ((Nat.le_add_right _ _).trans space) files bill f h u g
  refine ⟨Spool.Direct.Header.clocks_eq t q xs f h u g,
    Spool.Direct.Header.base_le t td.nodeCount q xs f h u g,
    Spool.Direct.Header.inside t td.nodeCount q xs f h u g,⟨w,out,paid.trans bound⟩,?_⟩
  intro c i l r s z a₁ p₁ b
  have storage := header_space valid B a Q D k v d old space files f h u g c i l r s z a₁ p₁ b
  refine storage.trans ?_
  dsimp only [xs,cap] at *
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.header_named
