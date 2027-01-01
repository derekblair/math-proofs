import URMDecisionHeaderPrice
import URMHeaderBound

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth

/-- The earlier observations now start at the remainder from
the vertex field. They see the input free cells a second time.
The other three old free sides are retained only once. -/
def headerSpace (t B N q m : ℕ) (xs f h u g : List Bool)
    (c : Tree (t+1)) (i j l r s w a b : ℕ) :=
  let free := Spool.Direct.Header.spent t q xs f h u
  combinedSpace t B N q m xs free c i j l r s w +
    Spool.Direct.Header.files t N q xs f h u g a b +
    Allocation.Preorder.registers (t+1) (Nat.log 2 q+1)

theorem header_space {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (d : ℕ) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let K := ceiling d t (xs.length+B+2)
    earlier t B td a Q D k v ≤ K →
    xs.length+CodeGen.Roster.Resident.reserve (t+1) td.nodeCount 0 ≤ K →
    Allocation.Preorder.files (t+1) (vertexLog V+1) td.nodeCount ≤ K →
    ∀ (f h u g : List Bool) (c : Tree (t+1)) (i j l r s w z y : ℕ),
      Allocation.overheadCost t td + (t+1) +
        headerSpace t B td.nodeCount q m xs f h u g c i j l r s w z y ≤
        500*K+30+2*f.length+h.length+u.length+g.length := by
  intro m xs q K old space files f h u g c i j l r s w z y
  have slots : t+1 ≤ K := by unfold CodeGen.Roster.Resident.reserve at space; omega
  have prev := combined_base valid B a Q D k v d old space
    (Spool.Direct.Header.spent t q xs f h u) c i j l r s w
  have len := Spool.Direct.Header.spent_length t q xs f h u
  have front := Spool.Direct.Header.files_le valid B a Q D f h u g z y
  have vertices := dimensions_le B td a Q D
  have alloc := (allocation_le valid B a Q D k v).trans old
  have eq : Nat.log 2 q = vertexLog V := rfl
  unfold headerSpace
  rw [eq]
  dsimp only [K,xs,m,q] at *
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.header_space
