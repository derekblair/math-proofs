import URMCodePumpTrace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Linker.Producer
variable {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (A : Finset (Code (Pins a E)))
    (gate : (Fin (b+q) → Bus d) → Output Bool)

include f in
theorem maskReady (fit : Fintype.card (Pins a E) < 2^d) :
    let mask := (positions b q).map (live a)
    Ready (b+q) ((pinTotal d mask).value,false,resetStrip d mask) := by
  refine ⟨mask_finishes a f fit,?_⟩
  simp only [resetStrip,List.length_map,(positions_spec b q).2.2]

/-- Load the initial phase and start the compact stack with a stop.
Neither the admitted set nor a count of proposals is an input. -/
def filterBits (fit : Fintype.card (Pins a E) < 2^d) : Tally (List Bool) :=
  let mask := (positions b q).map (live a)
  let p := pinTotal d mask
  let r := reload (b+q) (p.value,false,resetStrip d mask)
  pump gate r.value (maskReady a f fit).loaded ⟨[false],p.gates,1+r.traffic,0⟩

variable (spec : ∀ x, (gate (fields a f d x)).value = true ↔ x ∈ A)
    (fit : Fintype.card (Pins a E) < 2^d)

include spec in
theorem passing_order :
    (referenceCodes a f).filter (fun x => (gate (fields a f d x)).value) =
      (enumerate a f f.surjective A).map Subtype.val := by
  letI := codeOrder a f f.surjective
  obtain ⟨asc,all⟩ := product_spec a f
  have values :
      (collectCodes A (fun x => gate (fields a f d x)) spec (referenceCodes a f)).value =
        enumerate a f f.surjective A := by
    rw [enumerate_ordered]
    exact collect_order A (fun x => gate (fields a f d x)) spec (referenceCodes a f) asc all
  rw [← values,collect_values]

include spec in
theorem filterBits_eq :
    let xs := referenceCodes a f
    let ys := enumerate a f f.surjective A
    filterBits a f gate fit =
      ⟨framed a f d (ys.reverse.map Subtype.val),
        clockCost (b+q) d xs.length + (xs.map (fun x => (gate (fields a f d x)).gates)).sum,
        bankTraffic (b+q) d xs.length + 2*streamSize (b+q) d xs.length +
          streamSize (b+q) d ys.length,3*xs.length+2⟩ := by
  let mask := (positions b q).map (live a)
  let p := pinTotal d mask
  have start := pump_reload gate _ (maskReady a f fit)
    (fun n => (⟨[false],p.gates,1+n,0⟩ : Tally (List Bool)))
  have run := pump_eq a f gate p.value (resetStrip d mask) (referenceCodes a f)
    (false,resetStrip d mask) (mask_pulses a f fit) (maskReady a f fit)
    [] [] p.gates (1+2*bankWidth (b+q) d) 0
  have rev (us : List ↥A) :
      us.reverse.map Subtype.val = (us.map Subtype.val).reverse := by
    induction us with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.reverse_cons,List.map_append,ih,List.map_cons,List.map_nil]
  refine start.trans (run.trans ?_)
  simp only [passing_order a f A gate spec,List.append_nil,List.length_map,rev,
    p,mask,pinTotal_gates,(positions_spec b q).2.2,clockCost,bankTraffic,Nat.succ_mul,streamSize]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.maskReady
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.passing_order
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.filterBits_eq
