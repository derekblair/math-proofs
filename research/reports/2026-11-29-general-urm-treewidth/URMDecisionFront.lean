import URMDirectFrontMotion
import URMDecisionCombined

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Spool.Direct (prefixed)
open Memory.Frame (marks)

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- The new N allocator dispatches are charged directly in the
meter. Keep the grouped count of the controller and interpreter. -/
def frontWalk (t B N q m : ℕ) (xs f g bs : List Bool)
    (k : Bus (m+1)) (a : Request) : Option (Machine m × ℕ × ℕ) :=
  match Spool.Direct.Front.linked t B N q m xs f g with
  | none => none
  | some z =>
    let s := z.1.1.previous.result.program.value
    let r := Sieve.run (.send bs s k a) 1 0
    some (r.1,r.2.1+2*N,r.2.2+(linkedFees z.1+z.2))

theorem front_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card)
    (f g : List Bool) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let r := through t B td.nodeCount (Fintype.card V) m (prefixed t xs (f.drop (t+1)))
      (marks B) k (request v)
    frontWalk t B td.nodeCount (Fintype.card V) m xs f g (marks B) k (request v) =
      some (r.1,r.2.1+2*td.nodeCount,r.2.2+Spool.Direct.Control.overhead t td+
        Spool.Direct.Front.increase t td) := by
  simp only [frontWalk,Spool.Direct.Front.linked_named valid B a Q D,through,add_assoc]

theorem front_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (j d : ℕ) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let p := (Handoff.named t B td a Q D).1.previous.result
    let y := receive t B td.nodeCount (Fintype.card V) m xs (marks B) k (request v)
    let x := Machine.build t B td.nodeCount (Fintype.card V) xs (marks B) k (request v)
    let K := ceiling d t (xs.length+B+2)
    Sieve.run x 0 0 = (.halt y,j,y.receipt.transfer+y.total+
      Sieve.session (Nat.log 2 m+1+B) p.guard p.program.value) →
    xs.length+CodeGen.Roster.Resident.reserve (t+1) td.nodeCount 0 ≤ K →
    Allocation.Preorder.files (t+1) (vertexLog V+1) td.nodeCount ≤ K →
    y.charge (earlier t B td a Q D k v)+j ≤ K →
      ∀ f g, ∃ w, frontWalk t B td.nodeCount (Fintype.card V) m xs f g (marks B) k (request v) =
        some (.halt y,j+2*td.nodeCount,w) ∧
        w+(j+2*td.nodeCount) ≤ ceiling (d+10) t (xs.length+B+2) := by
  intro m xs p y x K halt size files bill f g
  let old := earlier t B td a Q D k v
  let cap := y.charge old+j+compatibilityWork t B td a Q D+directCharge t B td a Q D
  let r := through t B td.nodeCount (Fintype.card V) m (prefixed t xs (f.drop (t+1)))
    (marks B) k (request v)
  have h := through_named valid B a Q D k v j cap halt le_rfl (f.drop (t+1))
  change r.1 = .halt y ∧ r.2.1 = j ∧ r.2.2+j ≤ cap at h
  refine ⟨r.2.2+Spool.Direct.Control.overhead t td+Spool.Direct.Front.increase t td,?_,?_⟩
  · exact (front_eq valid B a Q D k v f g).trans
      (by change some (r.1,r.2.1+2*td.nodeCount,_) = _; rw [h.1,h.2.1])
  have slots : t+1 ≤ K := by unfold CodeGen.Roster.Resident.reserve at size; omega
  have h₁ := compatibility_le valid B a Q D k v
  have h₂ := direct_le valid B a Q D k v
  have h₃ := control_le valid B a Q D k v
  have alloc := allocation_le valid B a Q D k v
  have prep := Spool.Direct.Front.increase_le valid
  have vertices := dimensions_le B td a Q D
  have width : vertexLog V ≤ Fintype.card V := Nat.log_le_self _ _
  have room := ten_degrees d t (xs.length+B+2) (by omega)
  unfold cap old Account.charge at h
  unfold Account.charge at bill
  dsimp only [K,xs] at *
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.front_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.front_named
