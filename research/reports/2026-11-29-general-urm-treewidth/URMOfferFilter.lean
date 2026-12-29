import URMOfferPorts
import URMOfferCommit
import URMCodeStack

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer
open Sequential (emit)
open Routing (spanBits)

/-- Both admission and a successful stack write use the fetched
bits. Omit the vector parser from the execution path. -/
def screenPacket (h d : ℕ) (test : List Bool → Output Bool) (acc : Tally (List Bool))
    (work transfers : ℕ) (w : List Bool × ℕ) : Tally (List Bool) :=
  match w.1 with
  | [] => ⟨acc.value,acc.gates+work,acc.traffic+transfers+w.2,acc.control+1⟩
  | false::_ => ⟨acc.value,acc.gates+work,acc.traffic+transfers+w.2+1,acc.control+2⟩
  | true::s =>
    let r := Sequential.pull (spanBits d h) s
    let v := splitTest test (spanBits d h) (List.ofFn r.value) acc.value
    ⟨v.2.1.stack,acc.gates+work+(v.1.gates+keepFee h d),
      acc.traffic+transfers+w.2+r.reads+1+v.2.1.writes,acc.control+3⟩

theorem screenPacket_eq (h d : ℕ) (test : List Bool → Output Bool) (acc : Tally (List Bool))
    (work transfers : ℕ) (w : List Bool × ℕ) :
    screenPacket h d test acc work transfers w =
      screenOne (fun z : Fin h → Bus d => charged h d test (flat z)) acc work transfers w := by
  obtain ⟨xs,n⟩ := w
  cases xs with
  | nil => rfl
  | cons a s =>
    cases a with
    | false => rfl
    | true =>
      have eq := splitTest_eq test (List.ofFn (Sequential.pull (spanBits d h) s).value) acc.value
      simp only [List.length_ofFn] at eq
      simp only [screenPacket,screenOne,charged,flat_packet,eq] <;> rfl

variable {h d : ℕ}

/-- Keep the same tested phase flag, roll, reload and stop. -/
def pumpPacket (test : List Bool → Output Bool) (v : Bank d) (ok : Ready h v)
    (acc : Tally (List Bool)) : Tally (List Bool) :=
  if go : v.2.1 = true then screenPacket h d test acc 0 0 (emit [] [false])
  else
    let z := roll v.1 v.2.2
    let r := reload h (v.1,z.value)
    let out := screenPacket h d test acc z.gates r.traffic (emit [] (true::payload v.2.2))
    pumpPacket test r.value (ok.advance go).loaded out
termination_by remaining ok.1
decreasing_by exact reload_decreases ok go

theorem pumpPacket_eq (test : List Bool → Output Bool) (v : Bank d) (ok : Ready h v)
    (acc : Tally (List Bool)) :
    pumpPacket test v ok acc = pump (fun z : Fin h → Bus d => charged h d test (flat z)) v ok acc := by
  rw [pumpPacket,pump]
  by_cases go : v.2.1 = true
  · rw [dif_pos go,dif_pos go,screenPacket_eq]
  · rw [dif_neg go,dif_neg go]
    simp only [screenPacket_eq]
    exact pumpPacket_eq test _ (ok.advance go).loaded _
termination_by remaining ok.1
decreasing_by exact reload_decreases ok go

variable {b q : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (test : List Bool → Output Bool)
    (fit : Fintype.card (Pins a E) < 2^d)

/-- The consumer is called directly on raw packet bits, once
for every proposal independently of how many pass. -/
def filterPacket : Tally (List Bool) :=
  let mask := (positions b q).map (live a)
  let p := pinTotal d mask
  let r := reload (b+q) (p.value,false,resetStrip d mask)
  pumpPacket test r.value (maskReady a f fit).loaded ⟨[false],p.gates,1+r.traffic,0⟩

theorem filterPacket_eq :
    filterPacket a f test fit =
      filterBits a f (fun z : Fin (b+q) → Bus d => charged (b+q) d test (flat z)) fit := by
  simp only [filterPacket,filterBits,pumpPacket_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.screenPacket_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.pumpPacket_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.filterPacket_eq
