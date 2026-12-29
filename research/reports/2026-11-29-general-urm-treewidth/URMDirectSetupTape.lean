import URMForkStepTurnSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup
open Returns (Head)
open Sequential.Serial.Ribbon

/-- Transfer the allocator's output through an empty scratch head
onto the unconsumed dense suffix, in the original order. -/
def place (bits rest f g h : List Bool) :=
  Spindle.ForkStep.Turn.prepend ⟨bits,f⟩ ⟨[],g⟩ ⟨rest,h⟩

theorem place_eq (bits rest f g h : List Bool) :
    let z := place bits rest f g h
    z.1.live = [] ∧ z.2.1.live = bits ++ rest ∧ z.2.2 = 10*bits.length+2 := by
  obtain ⟨done,out,fee,_,_⟩ :=
    Raw.Storage.prepend_spec ⟨bits,f⟩ ⟨[],g⟩ ⟨rest,h⟩ rfl
  simp only [place,Spindle.ForkStep.Turn.prepend_eq]
  exact ⟨done,out,fee⟩

def tapeSpace (bits rest f g h : List Bool) (j : ℕ) :=
  let s := Spindle.ForkStep.Turn.beginPair ⟨bits,f⟩ ⟨[],g⟩ ⟨rest,h⟩
  Spindle.ForkStep.size (Spindle.ForkStep.Turn.observePair j s).data

/-- Vacated cells remain allocated. A free cell on the dense head
can be overwritten once, and the suffix itself is never shifted. -/
def tapeCells (bits rest f g h : List Bool) :=
  bits.length+f.length+max g.length bits.length+(rest.length+max h.length bits.length)

theorem tape_peak (bits rest f g h : List Bool) :
    (∀ j, tapeSpace bits rest f g h j ≤ tapeCells bits rest f g h) ∧
      tapeSpace bits rest f g h (4*bits.length+2) = tapeCells bits rest f g h := by
  have cap : Spindle.ForkStep.Turn.pairCapacity ⟨bits,f⟩ ⟨[],g⟩ ⟨rest,h⟩ =
      tapeCells bits rest f g h := by
    simp only [Spindle.ForkStep.Turn.pairCapacity,Spindle.cells,tapeCells,List.length_nil]
    omega
  simpa only [tapeSpace,cap] using
    Spindle.ForkStep.Turn.prepend_room ⟨bits,f⟩ ⟨[],g⟩ ⟨rest,h⟩ rfl

theorem fresh_peak (bits rest : List Bool) :
    (∀ j, tapeSpace bits rest [] [] [] j ≤ 3*bits.length+rest.length) ∧
      tapeSpace bits rest [] [] [] (4*bits.length+2) = 3*bits.length+rest.length := by
  have eq : tapeCells bits rest [] [] [] = 3*bits.length+rest.length := by
    simp only [tapeCells,List.length_nil]
    omega
  rw [← eq]
  exact tape_peak bits rest [] [] []

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.place_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.tape_peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.fresh_peak
