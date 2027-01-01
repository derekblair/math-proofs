import URMStorageSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth

def Bill.total (x : Bill) := x.storage+x.ports

theorem use_meter {k t R a p extra rest : ℕ} {x : Bill}
    (two : 2 ≤ R) (ok : covered x p) (cost : extra ≤ 9*p)
    (h : a+(p+rest) ≤ ceiling k t R) :
    a+(x.total+extra+rest) ≤ ceiling (k+5) t R := by
  have bound := Spool.amplify k t R two
  obtain ⟨storage,ports⟩ := ok
  unfold Bill.total
  omega

/-- Substitute the storage meter once, keeping the earlier
charges for arithmetic, routing, recovery and production. -/
theorem uniform_storage :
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
      let z := fun v : Question m => Storage.receiveBits t B td.nodeCount (Fintype.card V) m
        (Allocation.namedInput B td a Q D) (marks B) selector (request v)
      let extra := additional n p.guard s
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, (z (.unrank i)).1.transfer+((z (.unrank i)).2.total+extra+
        (clock+(added+(old+invoice x n p.guard s selector
          (Pulse.cost m) (downFee m) (fun v => v.unrank i))))) ≤ upper) ∧
      (∀ M, (z (.rank M)).1.transfer+((z (.rank M)).2.total+extra+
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
      (z v).1 = ⟨Raw.view (Pulse.session n p.guard s selector) v (Ribbon.price B n p.guard s),
        Delivery.deliveryFee B s⟩ ∧ covered (z v).2 (Ribbon.price B n p.guard s) := by
    obtain ⟨ans,bill⟩ := receive_spec valid B a Q D selector v
    have eq := ans.trans (Raw.receive_eq valid B a Q D selector v)
    rw [eq] at bill
    exact ⟨eq,bill⟩
  have cost := additional_le B n p.guard s
  constructor
  · intro i
    rw [(sent (.unrank i)).1]
    exact use_meter (k:=k) (t:=t) two (sent (.unrank i)).2 cost (lo i)
  · intro M
    rw [(sent (.rank M)).1]
    exact use_meter (k:=k) (t:=t) two (sent (.rank M)).2 cost (hi M)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.use_meter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.uniform_storage
