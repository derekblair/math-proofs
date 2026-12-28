import URMMillInvoice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth

/-- Keep the earlier charges even if they overlap. This is a
mathematical account evaluated on the named input. The last
term includes both cell outputs on every executed block. -/
def earlier {V : Type} [LinearOrder V] [Fintype V] (t B : ℕ) (td : NiceTD V)
    (a : Input V) (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) :=
  let m := td.introEdges.card
  let n := Nat.log 2 m+1+B
  let p := (Handoff.named t B td a Q D).1.previous.result
  let x := (framedPrepare t B td a Q D).value
  let old := Pulse.preparation t B td a Q D
  let added := Memory.Frame.price t B td a Q D
  let s := p.program.value
  let clock := Extent.increment n p.guard s
  let fee := match v with
    | .unrank i => invoice x n p.guard s selector (Pulse.cost m) (downFee m) (fun u => u.unrank i)
    | .rank M => invoice x n p.guard s selector (Pulse.cost m+4*m) (upFee m) (fun u => u.rank M)
  additional n p.guard s+((clock+(added+(old+fee)))+Mill.sessionCost n p.guard s)

def Account.charge (z : Account) (rest : ℕ) := z.receipt.transfer+(z.total+rest)

theorem include_decisions {k t R a p extra rest core : ℕ} (z : Account)
    (sent : z.receipt.transfer = a) (two : 2 ≤ R) (ok : within z p) (cost : extra ≤ 9*p)
    (h : a+(p+rest) ≤ ceiling k t R) (hc : core ≤ 2*rest) :
    z.charge (extra+(rest+core))+(z.decisions+3) ≤ ceiling (k+5) t R := by
  have bound := Spool.amplify k t R two
  have h' := total_le z p extra ok cost
  have ticks := ok.2
  unfold Account.charge
  omega

theorem uniform_decision :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1))
      (v : Question td.introEdges.card),
      let m := td.introEdges.card
      let xs := Allocation.namedInput B td a Q D
      let z := receive t B td.nodeCount (Fintype.card V) m xs (marks B) selector (request v)
      z.charge (earlier t B td a Q D selector v)+(z.decisions+3) ≤ ceiling k t (xs.length+B+2) := by
  obtain ⟨k,h⟩ := Delivery.uniform_delivery
  refine ⟨k+5,?_⟩
  intro V ord fin t td G valid B a Q D selector v
  obtain ⟨lo,hi⟩ := h valid B a Q D selector
  simp only [Delivery.receive_named,named_session valid B a Q D selector] at lo hi
  let n := Nat.log 2 td.introEdges.card+1+B
  let p := (Handoff.named t B td a Q D).1.previous.result
  have cost := additional_le B n p.guard p.program.value
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  obtain ⟨sent,ok⟩ := receive_spec valid B a Q D selector v
  have amount := congrArg Receipt.transfer sent
  cases v with
  | unrank i =>
    refine include_decisions (k:=k) (t:=t) _ amount two ok cost (lo i) ?_
    exact Mill.rest_le _ _ _ _ _ _ _ _ _ _ _
  | rank M =>
    refine include_decisions (k:=k) (t:=t) _ amount two ok cost (hi M) ?_
    exact Mill.rest_le _ _ _ _ _ _ _ _ _ _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.include_decisions
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.uniform_decision
