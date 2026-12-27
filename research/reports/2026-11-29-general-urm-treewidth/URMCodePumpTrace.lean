import URMCodePump

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Sequential (emit emit_spec)
variable {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (gate : (Fin (b+q) → Bus d) → Output Bool)

/-- Append a proposal to the processed prefix by prepending its whole
record to the stack, only when the fetched words pass. -/
theorem screenOne_eq (x : Code (Pins a E)) (prev : List (Code (Pins a E))) (tail : List Bool)
    (g t c work transfers : ℕ) :
    let z := gate (fields a f d x)
    let w := (b+q)*d+1
    screenOne gate ⟨framed a f d prev ++ tail,g,t,c⟩ work transfers
      (emit [] (true::payload (encodeStrip d (layout a f) x))) =
      ⟨framed a f d (if z.value then x::prev else prev) ++ tail,g+work+z.gates,
        t+transfers+2*w+(if z.value then w else 0),c+3⟩ := by
  cases e : (gate (fields a f d x)).value <;>
    simp only [emit_spec,List.cons_append,screenOne,takeWords_eq,e,Bool.false_eq_true,
      if_true,if_false,framed_cons,List.append_assoc,List.length_cons,payload_length] <;>
    congr 1 <;> omega

/-- The current bank was charged on entry. The remaining trace
contributes one bank per advance, two raw transfers per bit and
one stack write per passing bit. Its last phase sends a raw stop. -/
theorem pump_eq (top : Bus d) (last : Strip d) (cs : List (Code (Pins a E)))
    (s : Phase d) (tr : Pulses top (cs.map (encodeStrip d (layout a f))) s (true,last))
    (ok : Ready (b+q) (top,s)) (prev : List (Code (Pins a E))) (tail : List Bool)
    (g t c : ℕ) :
    let ys := cs.filter (fun x => (gate (fields a f d x)).value)
    pump gate (top,s) ok ⟨framed a f d prev ++ tail,g,t,c⟩ =
      ⟨framed a f d (ys.reverse ++ prev) ++ tail,
        g+cs.length*((b+q)*(10*d+6))+(cs.map (fun x => (gate (fields a f d x)).gates)).sum,
        t+cs.length*(2*bankWidth (b+q) d)+2*streamSize (b+q) d cs.length+ys.length*((b+q)*d+1),
        c+3*cs.length+2⟩ := by
  induction cs generalizing s prev g t c with
  | nil =>
    change s = (true,last) at tr
    subst s
    simp [pump_stop,streamSize]
  | cons x cs ih =>
    rw [List.map_cons,Pulses] at tr
    obtain ⟨rfl,more⟩ := tr
    rw [pump_more,screenOne_eq a f]
    have run := ih _ more (ok.advance (by decide : false ≠ true))
    cases e : (gate (fields a f d x)).value <;>
      simp only [advanceBank,e,Bool.false_eq_true,if_true,if_false,List.filter_cons,
        List.map_cons,List.sum_cons,List.length_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append,streamSize_succ,Nat.succ_mul,run] <;>
      congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.screenOne_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pump_eq
