import URMDeliveryLedger
import URMDeliverySolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery
open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth
open Memory.Frame (marks)

/-- Both possible decisions use the same six delivery channels.
Keep the previous row, recovery, preparation and serial charges. -/
theorem uniform_delivery :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let m := td.introEdges.card
      let n := Nat.log 2 m + 1 + B
      let p := (Handoff.named t B td a Q D).1.previous.result
      let x := (framedPrepare t B td a Q D).value
      let old := Pulse.preparation t B td a Q D
      let added := Memory.Frame.price t B td a Q D
      let s := p.program.value
      let clock := Extent.increment n p.guard s
      let z := receive t B td.nodeCount (Fintype.card V) m
        (Allocation.namedInput B td a Q D) (marks B) selector
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, z.work+(z.result.unrank i+(clock+(added+(old+invoice x n p.guard s selector
        (Pulse.cost m) (downFee m) (fun v => v.unrank i))))) ≤ upper) ∧
      (∀ M, z.work+(z.result.rank M+(clock+(added+(old+invoice x n p.guard s selector
        (Pulse.cost m+4*m) (upFee m) (fun v => v.rank M))))) ≤ upper) := by
  obtain ⟨k,h⟩ := uniform_ribbon
  refine ⟨Memory.degree k 0+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := h valid B a Q D selector
  intro m n p x old added s clock z upper
  let R := (Allocation.namedInput B td a Q D).length+B+2
  have two : 2 ≤ R := by unfold R; omega
  have hB : B ≤ R := by unfold R; omega
  have bank : bankSize n m+1 ≤ R := by
    have e : bankSize n m ≤ (Allocation.namedInput B td a Q D).length := bank_input B td a Q D
    unfold R
    omega
  have same : s = x.result.value.program.value :=
    congrArg Output.value (Extent.named_program valid B a Q D)
  have input : s.input.length = p.guard+bankSize n m := input_size valid B a Q D
  let w := Ribbon.session n (marks B) s.tape s.input s.force s.permit selector
  have sent : z = ⟨w,deliveryFee B s⟩ := receive_named t B td a Q D selector
  rw [sent]
  exact ⟨fun i => add_delivery (k:=k) (t:=t) (a:=w.unrank i) (b:=clock) (c:=added) (d:=old)
      two B x n p.guard s selector (Pulse.cost m) (downFee m) (fun v => v.unrank i)
      same input hB bank (lo i),
    fun M => add_delivery (k:=k) (t:=t) (a:=w.rank M) (b:=clock) (c:=added) (d:=old)
      two B x n p.guard s selector (Pulse.cost m+4*m) (upFee m) (fun v => v.rank M)
      same input hB bank (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery.uniform_delivery
