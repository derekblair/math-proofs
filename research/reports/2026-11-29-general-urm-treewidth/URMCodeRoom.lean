import URMCodeStack

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Sequential (emit emit_spec)
variable {h d : ℕ}

/-- Logical bits at every raw write, including the final zero. The
next constructor checks the updated stack after the current record
has been consumed. The bank occupies a separate fixed-width tape. -/
inductive TapeRoom (gate : (Fin h → Bus d) → Output Bool) (cap : ℕ) :
    Bank d → Tally (List Bool) → Prop where
  | stop (top : Bus d) (xs : Strip d) (acc : Tally (List Bool))
      (room : acc.value.length + 1 ≤ cap) :
      TapeRoom gate cap (top,true,xs) acc
  | more (top : Bus d) (xs : Strip d) (acc : Tally (List Bool))
      (room : acc.value.length + (emit [] (true::payload xs)).1.length ≤ cap)
      (next : TapeRoom gate cap (reload h (top,(roll top xs).value)).value
        (screenOne gate acc (roll top xs).gates (reload h (top,(roll top xs).value)).traffic
          (emit [] (true::payload xs)))) :
      TapeRoom gate cap (top,false,xs) acc

variable {b q : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (gate : (Fin (b+q) → Bus d) → Output Bool)

theorem screenOne_length (x : Code (Pins a E)) (acc : Tally (List Bool)) (work bits : ℕ) :
    (screenOne gate acc work bits (emit [] (true::payload (encodeStrip d (layout a f) x)))).value.length =
      acc.value.length + (if (gate (fields a f d x)).value then (b+q)*d+1 else 0) := by
  cases e : (gate (fields a f d x)).value <;>
    simp only [emit_spec,List.cons_append,screenOne,takeWords_eq,e,Bool.false_eq_true,
      if_true,if_false,List.length_append,List.length_cons,payload_length] <;> omega

/-- Reserve one raw record above all eventual successes, or one
extra stop above space for all proposals, whichever is smaller. -/
def tapeReserve (h d n m : ℕ) :=
  min (streamSize h d n) (m*(h*d+1)+(h*d+1))

theorem reserve_record (h d n m : ℕ) :
    h*d+1 ≤ tapeReserve h d (n+1) m := by
  rw [tapeReserve,streamSize_succ]
  exact le_min (by omega) (by omega)

theorem reserve_step (h d n m : ℕ) (keep : Bool) :
    (if keep then h*d+1 else 0) + tapeReserve h d n m ≤
      tapeReserve h d (n+1) (if keep then m+1 else m) := by
  have raw : tapeReserve h d n m ≤ streamSize h d n := min_le_left _ _
  have kept : tapeReserve h d n m ≤ m*(h*d+1)+(h*d+1) := min_le_right _ _
  unfold tapeReserve at raw kept ⊢
  rw [streamSize_succ]
  apply le_min
  · split <;> omega
  · cases keep <;> simp only [Bool.false_eq_true,if_true,if_false,Nat.succ_mul] <;> omega

theorem pump_room (top : Bus d) (last : Strip d) (cs : List (Code (Pins a E)))
    (s : Phase d) (tr : Pulses top (cs.map (encodeStrip d (layout a f))) s (true,last))
    (cap : ℕ) (acc : Tally (List Bool))
    (space : acc.value.length + tapeReserve (b+q) d cs.length
      (cs.filter (fun x => (gate (fields a f d x)).value)).length ≤ cap) :
    TapeRoom gate cap (top,s) acc := by
  induction cs generalizing s acc with
  | nil =>
    change s = (true,last) at tr
    subst s
    apply TapeRoom.stop
    have one : 1 ≤ tapeReserve (b+q) d 0 0 := by
      unfold tapeReserve streamSize
      simp only [zero_mul,zero_add]
      exact le_min le_rfl (by omega)
    simp only [List.filter_nil,List.length_nil] at space
    exact (Nat.add_le_add_left one acc.value.length).trans space
  | cons x cs ih =>
    rw [List.map_cons,Pulses] at tr
    obtain ⟨rfl,more⟩ := tr
    apply TapeRoom.more
    · simp only [emit_spec,List.length_append,List.length_nil,List.length_cons,payload_length,
        Nat.add_zero]
      rw [List.length_cons] at space
      exact (Nat.add_le_add_left (reserve_record (b+q) d cs.length _) acc.value.length).trans space
    · have width : (roll top (encodeStrip d (layout a f) x)).value.2.length = b+q := by
        simp only [roll_length,encodeStrip,layout,List.length_map,(positions_spec b q).2.2]
      rw [reload_eq (b+q) (top,(roll top (encodeStrip d (layout a f) x)).value) width]
      apply ih _ more
      rw [screenOne_length a f,Nat.add_assoc]
      have bound := reserve_step (b+q) d cs.length
        (cs.filter (fun y => (gate (fields a f d y)).value)).length
        (gate (fields a f d x)).value
      apply le_trans (Nat.add_le_add_left bound acc.value.length)
      cases e : (gate (fields a f d x)).value <;>
        simpa only [List.filter_cons,e,Bool.false_eq_true,if_true,if_false,List.length_cons]
          using space

/-- The actual initial bank and stack of the filter. The cardinalities
in the bound play no role in running either loop. -/
theorem filter_room (A : Finset (Code (Pins a E)))
    (spec : ∀ x, (gate (fields a f d x)).value = true ↔ x ∈ A)
    (fit : Fintype.card (Pins a E) < 2^d) :
    let mask := (positions b q).map (live a)
    let p := pinTotal d mask
    let r := reload (b+q) (p.value,false,resetStrip d mask)
    let n := Fintype.card (Code (Pins a E))
    TapeRoom gate (1+tapeReserve (b+q) d n A.card) r.value
      ⟨[false],p.gates,1+r.traffic,0⟩ := by
  let mask := (positions b q).map (live a)
  let p := pinTotal d mask
  let v : Bank d := (p.value,false,resetStrip d mask)
  let n := Fintype.card (Code (Pins a E))
  change TapeRoom gate (1+tapeReserve (b+q) d n A.card) (reload (b+q) v).value
    ⟨[false],p.gates,1+(reload (b+q) v).traffic,0⟩
  rw [reload_eq (b+q) v (maskReady a f fit).2]
  apply pump_room a f gate p.value (resetStrip d mask) (referenceCodes a f)
    (false,resetStrip d mask) (mask_pulses a f fit)
  have len : (referenceCodes a f).length = n := product_length a f
  simp only [passing_order a f A gate spec,List.length_map,len,(enumeration a f f.surjective A).2.2,
    List.length_cons,List.length_nil,le_refl]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.screenOne_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.reserve_record
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.reserve_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pump_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.filter_room
