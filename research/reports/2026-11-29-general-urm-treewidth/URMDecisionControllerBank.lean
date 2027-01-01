import URMDecisionSharedRoom
import URMDirectFineCuts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Linker.Allocation.Preorder
open Spool.Direct
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- The diagonal records pay for the clocks even when Y uses all K
units. Keep stale cells from all five heads at the bank maximum. -/
theorem controller_room (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (K r : ℕ) (size : (Allocation.namedInput B td a Q D).length+(t+1) ≤ K)
    (alloc : Allocation.overheadCost t td ≤ K)
    (heads : 2*r ≤ 8+9*(Producer.outlineBits (Producer.root t td)).length+4*(vertexLog V+1)) :
    r ≤ 5*K+5 := by
  let n := Nat.log 2 td.introEdges.card+1+B
  have diag : 6*Fintype.card V ≤ (Producer.denseBits n a Q D).length := by
    rw [Producer.dense_length]
    refine (Nat.mul_le_mul_left 6 (vertices_lower V)).trans ?_
    rw [Nat.mul_comm 6]
    exact Nat.mul_le_mul_left _ (by omega)
  have width : vertexLog V ≤ Fintype.card V := Nat.log_le_self _ _
  simp only [Allocation.namedInput,List.length_append] at size
  unfold Allocation.overheadCost at alloc
  unfold n at diag
  omega

def ControllerBank (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (f h u g : List Bool) (cap : ℕ) : Prop :=
  let k := vertexLog V
  let q := Fintype.card V
  let n := Nat.log 2 td.introEdges.card+1+B
  let H := (allPairs V).card
  let o := Producer.root t td
  let y := Producer.outlineBits o
  let xs := Allocation.namedInput B td a Q D
  let w := (Header.start (Header.pack t q xs f) h u).2.1
  let ds := Producer.denseBits n a Q D
  let f₀ := Header.vacantInput t B td a Q D f h u
  let r := Header.turned (Allocation.blank (t+1) (k+1)) (Header.source t q xs f h u) g
  let es := (orientList k (Producer.pairs o)).value
  let obs := Header.files t td.nodeCount q xs f h u g
  let bank := Header.BankCut (k := k+1+k) obs (Header.backing t td u g)
    (k+1) td.nodeCount H w ds (Header.oldSide y f₀) es
  r = ⟨y ++ ds,OperandTape.vacate y.reverse f₀⟩ ∧
    Control.Fine.Heads.Together bank (sharedPeak t B td a Q D f h u g)
      (sharedSpace t B td a Q D f h u g) cap o ds r.free

theorem controller_bank (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) (K cap : ℕ)
    (size : (Allocation.namedInput B td a Q D).length+(t+1) ≤ K)
    (alloc : Allocation.overheadCost t td ≤ K)
    (files : Allocation.Preorder.files (t+1) (vertexLog V+1) td.nodeCount ≤ K)
    (mem : tagRoom B td ≤ 2*K) (limit : 15*K+18+f.length+h.length+u.length+g.length ≤ cap) :
    ControllerBank t B td a Q D f h u g cap := by
  delta ControllerBank
  intro k q n H o y xs w ds f₀ r es obs bank
  refine ⟨?_,?_⟩
  · simp only [r,Header.source_eq,xs,Allocation.namedInput,k,Header.turned_eq,
      Allocation.translate_root valid,y,o,ds,n,f₀,Header.vacantInput]
  · have peak : EdgeTape.TagClock.Attains bank (sharedPeak t B td a Q D f h u g) :=
      (shared_bank valid B a Q D f h u g).2.1
    apply Control.Fine.Heads.together peak o ds r.free
    intro z hz
    have extra := controller_room t B td a Q D K z size alloc hz
    have base := shared_space valid B a Q D f h u g K size alloc files mem
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.controller_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.controller_bank
