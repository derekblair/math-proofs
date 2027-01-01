import URMAllocationStampTree
import URMDecisionSetup
import URMDirectCarryRelease
import URMDirectFineResult
import URMDirectObserve
import URMDirectSettlementInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Spool.Direct (prefixed)
open Memory.Frame (marks)

theorem ten_degrees (d t R : ℕ) (two : 2 ≤ R) :
    619*ceiling d t R + 32 ≤ ceiling (d+10) t R := by
  let e := (d+270)*(t+1)*(Nat.log 2 (t+2)+1)
  have pos : 0 < R := by omega
  have large : 0 < ceiling d t R := by unfold ceiling; positivity
  have scalar : 1024 ≤ R^10 := Nat.pow_le_pow_left two 10
  have exp : e ≤ (d+10+270)*(t+1)*(Nat.log 2 (t+2)+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  calc
    _ ≤ 1024*ceiling d t R := by omega
    _ = (R^d * 1024)*2^e := by
      change 1024*(R^d * 2^e) = _
      rw [← mul_assoc,mul_comm 1024]
    _ ≤ ceiling (d+10) t R := by
      rw [ceiling,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ scalar)
        (Nat.pow_le_pow_right (by decide : 0 < 2) exp)

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem controlled_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (j d : ℕ) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let p := (Handoff.named t B td a Q D).1.previous.result
    let y := receive t B td.nodeCount (Fintype.card V) m xs (marks B) k (request v)
    let x := Machine.build t B td.nodeCount (Fintype.card V) xs (marks B) k (request v)
    Sieve.run x 0 0 = (.halt y,j,y.receipt.transfer+y.total+
      Sieve.session (Nat.log 2 m+1+B) p.guard p.program.value) →
    xs.length ≤ ceiling d t (xs.length+B+2) →
    y.charge (earlier t B td a Q D k v)+j ≤ ceiling d t (xs.length+B+2) →
      ∀ f, ∃ w, controlled t B td.nodeCount (Fintype.card V) m (prefixed t xs f)
          (marks B) k (request v) = some (.halt y,j+2*td.nodeCount,w) ∧
        preparedWalk t B td.nodeCount (Fintype.card V) m (prefixed t xs f)
          (Spool.Direct.Setup.word (Fintype.card V)) (marks B) k (request v) =
            some (.halt y,j+2*td.nodeCount,w+Spool.Direct.Setup.extra t td.nodeCount
              (Fintype.card V) xs) ∧
        w+Spool.Direct.Setup.extra t td.nodeCount (Fintype.card V) xs+(j+2*td.nodeCount) ≤
          ceiling (d+10) t (xs.length+B+2) := by
  intro m xs p y x halt size bill f
  let old := earlier t B td a Q D k v
  let cap := y.charge old+j+compatibilityWork t B td a Q D+directCharge t B td a Q D
  have h := through_named valid B a Q D k v j cap halt le_rfl f
  have h₁ := compatibility_le valid B a Q D k v
  have h₂ := direct_le valid B a Q D k v
  have h₃ := control_le valid B a Q D k v
  have alloc := allocation_le valid B a Q D k v
  have prep := Spool.Direct.Setup.extra_le valid B a Q D
  have vertices := dimensions_le B td a Q D
  have width : vertexLog V ≤ Fintype.card V := Nat.log_le_self _ _
  have room := ten_degrees d t (xs.length+B+2) (by omega)
  let r := through t B td.nodeCount (Fintype.card V) m (prefixed t xs f) (marks B) k (request v)
  change r.1 = .halt y ∧ r.2.1 = j ∧ r.2.2+j ≤ cap at h
  refine ⟨r.2.2+Spool.Direct.Control.overhead t td,?_,?_,?_⟩
  · exact (controlled_eq valid B a Q D k v f).trans
      (by change some (r.1,r.2.1+2*td.nodeCount,_) = _; rw [h.1,h.2.1])
  · exact (prepared_eq valid B a Q D k v f).trans
      (by change some (r.1,r.2.1+2*td.nodeCount,_) = _; rw [h.1,h.2.1])
  · unfold cap old Account.charge at h
    unfold Account.charge at bill
    dsimp only [xs] at *
    omega

/-- Reserve setup, reader, writer and controller together, even though
their individual maxima can occur at different nodes. -/
def combinedSpace (t B N q m : ℕ) (xs f : List Bool) (c : Tree (t+1)) (i h l j u v : ℕ) :=
  let x := prefixed t xs f
  Spool.Direct.Setup.sample t N q xs u v + Spool.Direct.observe t B N q m xs f c i h l +
    max (Spool.Direct.settlement t B N q m x) (Spool.Direct.run t B N q m x).1.work +
    max (Spool.Direct.Control.room (Spool.Direct.Control.dispatch t B N q m x j).1)
      (Spool.Direct.Control.Fine.sample t B N q m x j)

theorem combined_base (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (d : ℕ) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let cap := ceiling d t (xs.length+B+2)
    earlier t B td a Q D k v ≤ cap →
    xs.length+CodeGen.Roster.Resident.reserve (t+1) td.nodeCount 0 ≤ cap →
    ∀ f c i h l j u w, Allocation.overheadCost t td + (t+1) +
      combinedSpace t B td.nodeCount (Fintype.card V) m xs f c i h l j u w ≤
      485*cap+23+f.length := by
  intro m xs cap old space f c i h l j u w
  have slots : t+1 ≤ cap := by
    unfold CodeGen.Roster.Resident.reserve at space
    omega
  have setup := Spool.Direct.Setup.sample_le valid B a Q D u w
  have reader := Spool.Direct.observe_named valid B a Q D f c i h l
  have writer := Spool.Direct.settlement_le t B td.nodeCount (Fintype.card V) m (prefixed t xs f)
  have account := (direct_named valid B a Q D k v f).2
  have fee := direct_le valid B a Q D k v
  have alloc := (allocation_le valid B a Q D k v).trans old
  have control := Spool.Direct.Control.dispatch_room valid B a Q D f j
  have sample := (Spool.Direct.Control.Fine.sample_le t B td.nodeCount (Fintype.card V) m
    (prefixed t xs f) j).trans (Spool.Direct.Control.dispatch_room valid B a Q D f 0)
  have vertices := dimensions_le B td a Q D
  have width : vertexLog V ≤ Fintype.card V := Nat.log_le_self _ _
  have len : (Producer.input t B td a Q D).length ≤ Allocation.overheadCost t td+xs.length := by
    simp only [Producer.input,Allocation.overheadCost,xs,Allocation.namedInput,List.length_append]
    omega
  unfold combinedSpace
  dsimp only [cap,xs,m] at *
  omega

theorem combined_le (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (d : ℕ) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let cap := ceiling d t (xs.length+B+2)
    earlier t B td a Q D k v ≤ cap →
    xs.length+CodeGen.Roster.Resident.reserve (t+1) td.nodeCount 0 ≤ cap →
    ∀ f c i h l j u w, Allocation.overheadCost t td + (t+1) +
      combinedSpace t B td.nodeCount (Fintype.card V) m xs f c i h l j u w ≤
      ceiling (d+10) t (xs.length+B+2)+f.length := by
  intro m xs cap old space f c i h l j u w
  refine (combined_base valid B a Q D k v d old space f c i h l j u w).trans ?_
  have room := ten_degrees d t (xs.length+B+2) (by omega)
  dsimp only [xs] at *
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.ten_degrees
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.controlled_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.combined_base
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.combined_le
