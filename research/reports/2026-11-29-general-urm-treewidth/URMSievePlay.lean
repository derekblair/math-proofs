import URMSieveDeck

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)

/-- Follow the program once, accumulating the arithmetic ledger
in tail position. The final pin does not call the core. -/
def sweep : List Bool → List Bool → Deck → ℕ → (Head × Deck) × ℕ
  | [], f, u, p => ((⟨[],f⟩,u),p)
  | b::bs, f, u, p =>
    let z := stepBoth u
    sweep bs (b::f) z.1 (p+z.2)

theorem sweep_eq (bs f : List Bool) (u : Deck) (p : ℕ) :
    sweep bs f u p = (Storage.drive bs f u,p+Mill.observe bs u) := by
  induction bs generalizing f u p with
  | nil => rfl
  | cons b bs ih =>
    simp only [sweep,stepBoth_eq,ih,Storage.drive,Mill.observe,add_assoc]

def play (k : Kit) (t b : List Bool) : (PlayedBits × Bill) × ℕ :=
  let x := sweep k.steps [] (startDeck k t b) 0
  let y := terminal x.1.2
  let z := report y
  ((z.1,⟨z.2,y.ports⟩),x.2)

theorem play_eq (k : Kit) (t b : List Bool) :
    play k t b = (measuredPlay k t b,Mill.onPlay k t b) := by
  simp only [play,sweep_eq,measuredPlay,Storage.consume,Mill.onPlay,zero_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.sweep_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.play_eq
