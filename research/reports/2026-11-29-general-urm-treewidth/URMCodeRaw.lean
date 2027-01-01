import URMCodeWriter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E)

/-- The generator takes only activity wires followed by constant enables.
The equivalence is needed for readback, not for running the counter. -/
theorem layout_mask :
    (positions b q).map (live a) = (layout a f).map Option.isSome := by
  have eq : Option.isSome ∘ coordinate a f = live a := by
    funext x
    cases x with
    | inl i => cases h : a i <;> simp [coordinate,live,h]
    | inr e => rfl
  rw [layout,List.map_map,eq]

/-- Reference proposals occur only in specifications and proofs. -/
def referenceCodes := product (indices (Fintype.card (Pins a E)+1)) (layout a f)

def framed (d : ℕ) (cs : List (Code (Pins a E))) :=
  marked (cs.map (encodeStrip d (layout a f)))

theorem mask_pulses (fit : Fintype.card (Pins a E) < 2^d) :
    let mask := (positions b q).map (live a)
    Pulses (pinTotal d mask).value ((referenceCodes a f).map (encodeStrip d (layout a f)))
      (false,resetStrip d mask) (true,resetStrip d mask) := by
  have len : (active (layout a f)).length = Fintype.card (Pins a E) :=
    (pinList_spec a f).2.2
  have pins := pinTotal_value (d := d) (layout a f) (by rw [len]; exact fit)
  rw [len] at pins
  simp only [layout_mask a f,pins]
  exact pulses_product (layout a f) (layout_nodup a f) fit

include f in
theorem mask_finishes (fit : Fintype.card (Pins a E) < 2^d) :
    let mask := (positions b q).map (live a)
    Finishes (pinTotal d mask).value (false,resetStrip d mask) :=
  ⟨_,stops_pulses _ _ _ _ (mask_pulses a f fit)⟩

def rawStream (fit : Fintype.card (Pins a E) < 2^d) :=
  writeMask d ((positions b q).map (live a)) (mask_finishes a f fit)

theorem rawStream_eq (fit : Fintype.card (Pins a E) < 2^d) :
    let n := (referenceCodes a f).length
    rawStream a f fit =
      ⟨framed a f d (referenceCodes a f),clockCost (b+q) d n,streamSize (b+q) d n,n+1⟩ := by
  have w : ∀ r ∈ (referenceCodes a f).map (encodeStrip d (layout a f)), r.length = b+q := by
    intro r hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    simp only [encodeStrip,layout,List.length_map,(positions_spec b q).2.2]
  have eq := writePhase_spec _ _ _ _ (mask_pulses a f fit) w (mask_finishes a f fit)
  simp only [rawStream,writeMask,eq,pinTotal_gates,List.length_map,(positions_spec b q).2.2,
    marked_length,clockCost,framed]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.layout_mask
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.mask_pulses
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.mask_finishes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.rawStream_eq
