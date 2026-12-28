import URMAlignMeter
import URMOfferFilter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open Sequential (pull)
variable {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The actual mask supplies both the total count and bank reset.
The activity function is needed only to establish termination. -/
def launch (a : Fin b → Bool) (f : Fin q ≃ E) (test : List Bool → Output Bool)
    (fit : Fintype.card (Pins a E) < 2^d)
    (xs : List Bool) (h : xs = (positions b q).map (live a)) :=
  let p := pinTotal d xs
  let r := reload (b+q) (p.value,false,resetStrip d xs)
  have ready : Ready (b+q) r.value := by
    unfold r p
    rw [h]
    exact (maskReady a f fit).loaded
  Offer.pumpPacket test r.value ready ⟨[false],p.gates,1+r.traffic,0⟩

theorem launch_eq (a : Fin b → Bool) (f : Fin q ≃ E) (test : List Bool → Output Bool)
    (fit : Fintype.card (Pins a E) < 2^d)
    (xs : List Bool) (h : xs = (positions b q).map (live a)) :
    launch a f test fit xs h = Offer.filterPacket a f test fit := by
  subst xs
  rfl

def prime (b w : ℕ) (xs : List Bool) (r : Measured) (hr : r = measure b w xs)
    (f : Fin q ≃ E) (test : List Bool → Output Bool) :=
  let u := enable q r.rev
  let a := (pull b xs).value
  let fit := pin_capacity a f (fits_word b b q)
  extraWork u.2 (launch a f test fit u.1 (by
    unfold u
    rw [hr]
    exact congrArg Prod.fst (measured_mask b w q xs)))

theorem prime_eq (b w : ℕ) (xs : List Bool) (r : Measured) (hr : r = measure b w xs)
    (f : Fin q ≃ E) (test : List Bool → Output Bool)
    (a : Fin b → Bool) (ha : (pull b xs).value = a) :
    prime b w xs r hr f test = extraWork (3*q+5*b+2)
      (filterBits a f
        (fun z => Offer.charged (b+q) (slotDepth b b q) test (Offer.flat z))
        (pin_capacity a f (fits_word b b q))) := by
  subst a
  subst r
  simp only [prime,launch_eq,Offer.filterPacket_eq,measured_mask]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.launch_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.prime_eq
