import URMRawSolver
import URMRawCharge

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth

theorem add_cost {k t R a p u z : ℕ} (two : 2 ≤ R) (extra : u ≤ 9*p)
    (old : a+(p+z) ≤ ceiling k t R) :
    a+(p+u+z) ≤ ceiling (k+5) t R := by
  have h := Spool.amplify k t R two
  omega

/-- Bound delivery, the emitted allowance, the raw word
surcharge and every earlier term on the same named input. -/
theorem uniform_raw :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let m := td.introEdges.card
      let n := Nat.log 2 m+1+B
      let p := (Handoff.named t B td a Q D).1.previous.result
      let x := (framedPrepare t B td a Q D).value
      let old := Pulse.preparation t B td a Q D
      let added := Memory.Frame.price t B td a Q D
      let s := p.program.value
      let clock := Extent.increment n p.guard s
      let z := fun v : Question m => receiveBits t B td.nodeCount (Fintype.card V) m
        (Allocation.namedInput B td a Q D) (marks B) selector (request v)
      let extra := additional n p.guard s
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, (z (.unrank i)).transfer+((z (.unrank i)).answer.paid+extra+
        (clock+(added+(old+invoice x n p.guard s selector
          (Pulse.cost m) (downFee m) (fun v => v.unrank i))))) ≤ upper) ∧
      (∀ M, (z (.rank M)).transfer+((z (.rank M)).answer.paid+extra+
        (clock+(added+(old+invoice x n p.guard s selector
          (Pulse.cost m+4*m) (upFee m) (fun v => v.rank M))))) ≤ upper) := by
  obtain ⟨k,h⟩ := Delivery.uniform_delivery
  refine ⟨k+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := h valid B a Q D selector
  simp only [Delivery.receive_named,named_session valid B a Q D selector] at lo hi
  intro m n p x old added s clock z extra upper
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  have sent (v : Question m) :
      z v = ⟨Raw.view (Pulse.session n p.guard s selector) v (Ribbon.price B n p.guard s),
        Delivery.deliveryFee B s⟩ := receive_eq valid B a Q D selector v
  have cost := additional_le B n p.guard s
  constructor
  · intro i
    rw [sent]
    exact add_cost (k:=k) (t:=t) two cost (lo i)
  · intro M
    rw [sent]
    exact add_cost (k:=k) (t:=t) two cost (hi M)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.add_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.uniform_raw
