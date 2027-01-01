import URMCodeTrace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {d h : ℕ} {I : Type}

/-- Accumulate the common maximum from the enable bits themselves. -/
def pinTotal (d : ℕ) : List Bool → Output (Bus d)
  | [] => ⟨digits d 0,0⟩
  | enabledBit::xs =>
    let t := pinTotal d xs
    let z := ripple d t.value (zero d) enabledBit
    ⟨z.value.1,t.gates+z.gates⟩

theorem pinTotal_gates (d : ℕ) (mask : List Bool) :
    (pinTotal d mask).gates = mask.length*(5*d) := by
  induction mask with
  | nil => simp [pinTotal]
  | cons enabledBit xs ih => simp only [pinTotal,ih,ripple_gates,List.length_cons,Nat.succ_mul]

theorem pinTotal_value (xs : List (Option I)) (fit : (active xs).length < 2^d) :
    (pinTotal d (xs.map Option.isSome)).value = digits d (active xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none =>
      change (ripple d (pinTotal d (xs.map Option.isSome)).value (zero d) false).value.1 =
        digits d (active xs).length
      rw [rankCount_miss]
      exact ih fit
    | some i =>
      change (active xs).length+1 < 2^d at fit
      change (ripple d (pinTotal d (xs.map Option.isSome)).value (zero d) true).value.1 =
        digits d ((active xs).length+1)
      rw [ih (by omega)]
      exact Linker.tick_value fit

/-- Fuel is only a ceiling for structural recursion. The carry bit
terminates the traversal, independently of the number of live pins. -/
def clockRows (top : Bus d) : ℕ → Phase d → Output (List (Strip d))
  | 0, _ => ⟨[],0⟩
  | n+1, (true,_) => ⟨[],0⟩
  | n+1, (false,x) =>
    let z := roll top x
    let t := clockRows top n z.value
    ⟨x::t.value,t.gates+z.gates⟩

theorem clockRows_spec (top : Bus d) (xs : Strip d) (rs : List (Strip d))
    (s : Phase d) (runTrace : Pulses top rs s (true,xs))
    (width : ∀ r ∈ rs, r.length = h) (fuel : ℕ) (room : rs.length < fuel) :
    clockRows top fuel s = ⟨rs,rs.length*(h*(10*d+6))⟩ := by
  induction rs generalizing s fuel with
  | nil =>
    change s = (true,xs) at runTrace
    subst s
    cases fuel with
    | zero => omega
    | succ n => simp [clockRows]
  | cons r rs ih =>
    rw [Pulses] at runTrace
    rw [List.length_cons] at room
    cases fuel with
    | zero => omega
    | succ n =>
      have tail := ih (s := (roll top r).value) (fuel := n) runTrace.2
        (fun y hy => width y (List.mem_cons_of_mem r hy)) (by omega)
      simp only [runTrace.1,clockRows,tail,roll_gates,width r (by simp),List.length_cons,
        Nat.succ_mul]

def clockCost (h d count : ℕ) := h*(5*d) + count*(h*(10*d+6))

/-- No digit bank or list of typed assignments is an input to the clock. -/
def generate (d : ℕ) (mask : List Bool) : Output (List (Strip d)) :=
  let p := pinTotal d mask
  let z := clockRows p.value ((2^d)^mask.length+1) (false,resetStrip d mask)
  ⟨z.value,p.gates+z.gates⟩

variable [Fintype I] [DecidableEq I]

/-- Even with no blank positions the final carry is observed before
the structural ceiling is reached. -/
theorem clock_room (fit : Fintype.card I < 2^d) (bound : Fintype.card I ≤ h) :
    Fintype.card (Code I) < (2^d)^h+1 := by
  rw [Code,Fintype.card_fun,Fintype.card_fin]
  exact Nat.lt_succ_of_le ((Nat.pow_le_pow_left (Nat.succ_le_of_lt fit) _).trans
    (Nat.pow_le_pow_right (by positivity) bound))

theorem generate_spec (xs : List (Option I)) (nd : (active xs).Nodup)
    (len : (active xs).length = Fintype.card I) (fit : Fintype.card I < 2^d)
    (size : (product (indices (Fintype.card I+1)) xs).length = Fintype.card (Code I)) :
    generate d (xs.map Option.isSome) =
      ⟨(product (indices (Fintype.card I+1)) xs).map (encodeStrip d xs),
        clockCost xs.length d (Fintype.card (Code I))⟩ := by
  let rs := (product (indices (Fintype.card I+1)) xs).map (encodeStrip d xs)
  have width : ∀ r ∈ rs, r.length = xs.length := by
    intro r hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    simp only [encodeStrip,List.length_map]
  have bound : Fintype.card I ≤ xs.length := by
    rw [← len]
    exact List.length_filterMap_le ..
  have count : rs.length = Fintype.card (Code I) := by simp only [rs,List.length_map,size]
  have room : rs.length < (2^d)^xs.length+1 := by
    rw [count]
    exact clock_room fit bound
  have run := clockRows_spec _ _ rs _ (pulses_product xs nd fit) width _ room
  have pins := pinTotal_value (d := d) xs (by rw [len]; exact fit)
  rw [len] at pins
  rw [count] at run
  simp only [generate,pins,pinTotal_gates,List.length_map,run,clockCost]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pinTotal_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pinTotal_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.clockRows_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.clock_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.generate_spec
