import URMFrameReader

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest KeyBits KeyBits.Canon
variable {b u v : ℕ}

/-- One allowance even for the maximal, fully populated frame. -/
def budget (b : ℕ) :=
  let k := keyWidth b
  64*(k*k)+224*k+32

theorem charge_le (hu : u ≤ 3*b) (hv : v ≤ 3*b) :
    charge b u v (rowWidth b u v) ≤ budget b := by
  let K := keyWidth b
  have len : u+1+(v+1+rowWidth b u v) ≤ K := frame_length hu hv
  obtain ⟨bs,ns,ds⟩ := dims_le b
  have init := initPrice_le b
  have gen := Nat.mul_le_mul ns (show 5*(7*b+1)+16 ≤ 5*K+16 by omega)
  have slot := Nat.mul_le_mul bs (show 7*depth b+8 ≤ 7*K+8 by omega)
  have edge := Nat.mul_le_mul (show v ≤ K by omega) (show 3*(7*depth b+1)+5 ≤ 21*K+8 by omega)
  have finish := toll_le len
  change (7*b+1)*(5*(7*b+1)+16) ≤ K*(5*K+16) at gen
  change b*(7*depth b+8) ≤ K*(7*K+8) at slot
  rw [show K*(5*K+16) = 5*(K*K)+16*K by ring] at gen
  rw [show K*(7*K+8) = 7*(K*K)+8*K by ring] at slot
  rw [show K*(21*K+8) = 21*(K*K)+8*K by ring] at edge
  simp only [charge,scanPrice,budget]
  omega

def fee (p : Payload b) :=
  charge b p.privateCount p.edgeCount (rowWidth b p.privateCount p.edgeCount)

def rowCost (a : Program.State b) := fee (payload a)

theorem rowCost_le (a : Program.State b) (h : Good (labelOf a)) :
    rowCost a ≤ budget b :=
  charge_le (b := b) (u := a.1) (v := a.2.1) h.2.1 h.2.2.1

theorem space_le (hu : u ≤ 3*b) (hv : v ≤ 3*b)
    (xs : List Bool) (len : xs.length = rowWidth b u v) :
    let w := tag u (tag v xs)
    let K := keyWidth b
    (assemble w).blank.length ≤ K ∧ (schedule w).length ≤ 2*K ∧
      (assemble w).writes.length ≤ K*K+5*K := by
  let w := tag u (tag v xs)
  have size : w.length ≤ keyWidth b := by
    simp only [w,tag_length,len]
    exact frame_length hu hv
  obtain ⟨a,c,d⟩ := storage w
  have sq := Nat.mul_le_mul size size
  have count := ramp_eq 0 w.length
  rw [mul_zero,zero_mul,zero_add] at count
  change (assemble w).blank.length ≤ keyWidth b ∧ (schedule w).length ≤ 2*keyWidth b ∧
    (assemble w).writes.length ≤ keyWidth b*keyWidth b+5*keyWidth b
  rw [a,c,d]
  exact ⟨size,Nat.mul_le_mul_left _ size,by omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.charge_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.rowCost_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.space_le
