import URMDecisionTagPeak
import URMHeaderBankCuts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Linker.Allocation.Preorder
open Spool.Direct
open EdgeTape.TagClock (Attains)
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- Additional register allowances from the earlier column and tag
bounds. The preorder register file is still counted separately. -/
def columnReserve (v n m H : ℕ) :=
  2*v+1 + 10*v + (v+v+EdgeTape.ReverseBank.width n) +
    2*EdgeTape.ReverseBank.area (v+v) n m (H-m)

def sharedPeak (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (f h u g : List Bool) :=
  let v := vertexLog V+1
  let m := td.introEdges.card
  let n := Nat.log 2 m+1+B
  let H := (allPairs V).card
  let o := Producer.root t td
  let obs := Header.files t td.nodeCount (Fintype.card V) (Allocation.namedInput B td a Q D) f h u g
  obs td.nodeCount (2*(Producer.outlineBits o).length+1) +
    Header.bankGrowth v td.nodeCount H (H*(v+v))
      (Producer.denseBits n a Q D).length (Endpoints.stream (Producer.pairs o)).length

def SharedBank (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (f h u g : List Bool) : Prop :=
  let k := vertexLog V
  let q := Fintype.card V
  let m := td.introEdges.card
  let n := Nat.log 2 m+1+B
  let H := (allPairs V).card
  let o := Producer.root t td
  let xs := Allocation.namedInput B td a Q D
  let w := (Header.start (Header.pack t q xs f) h u).2.1
  let ds := Producer.denseBits n a Q D
  let old := Header.oldSide (Producer.outlineBits o) (Header.vacantInput t B td a Q D f h u)
  let es := (orientList k (Producer.pairs o)).value
  let base := Header.backing t td u g
  let obs := Header.files t td.nodeCount q xs f h u g
  let top := sharedPeak t B td a Q D f h u g
  Header.Reused t B td a Q D f h u g ∧
    Attains (Header.BankCut (k := k+1+k) obs base (k+1) td.nodeCount H w ds old es) top ∧
    top = base + EdgeTape.TagClock.Tapes.retained k td.nodeCount n m (H-m) w
      ⟨ds,old⟩ (Motion.fresh (EdgeTape.words es).reverse)

theorem shared_bank (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    SharedBank t B td a Q D f h u g := by
  delta SharedBank
  intro k q m n H o xs w ds old es base obs top
  let A := obs td.nodeCount (2*(Producer.outlineBits o).length+1)
  have setup : (∀ i j, obs i j ≤ A) ∧
      A = base + Spindle.cells w + (ds.length + old.length) :=
    Header.shared_setup valid B a Q D f h u g
  have prior := (tag_peak t B td a Q D f h u).2.2.2.1
  obtain ⟨eq,peak⟩ := prior old
  have len : ds.length = H*EdgeTape.ReverseBank.width n := Producer.dense_length n a Q D
  have edge : (EdgeTape.words es).length = (Endpoints.stream (Producer.pairs o)).length :=
    EdgeTape.batch_length _
  have high : top = A + Header.bankGrowth (k+1) td.nodeCount H (H*((k+1)+(k+1)))
      ds.length (EdgeTape.words es).length := by rw [edge] <;> rfl
  have endSize : EdgeTape.TagClock.Tapes.retained k td.nodeCount n m (H-m) w
      ⟨ds,old⟩ (Motion.fresh (EdgeTape.words es).reverse) =
      EdgeTape.TagClock.Tapes.combined (k+1) td.nodeCount H (H*((k+1)+(k+1)))
        ds.length (EdgeTape.words es).length w + old.length := by
    rw [len]
    exact eq
  refine ⟨Header.reused_named valid B a Q D f h u g,?_,?_⟩
  · rw [high]
    apply Header.bank_max obs base _ _ _ _ A w ds old es setup.1 setup.2
    rw [← endSize]
    exact peak
  · rw [high,endSize,setup.2]
    unfold Header.bankGrowth EdgeTape.TagClock.Tapes.combined EdgeTape.ReverseBank.total
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.sharedPeak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.shared_bank
