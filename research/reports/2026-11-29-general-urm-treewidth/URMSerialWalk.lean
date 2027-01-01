import URMSerialUp

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
variable {m : ℕ}

theorem retire_boost {α : Type} (m : ℕ) (z : Pulse.Trace α) (f : ℕ) :
    Pulse.retire m (boost z f) = boost (Pulse.retire m z) f := by
  simp only [Pulse.retire,boost]
  congr 1 <;> omega

def downward (p : Test m) (q d : Bus m) (x : Bus (m+1)) :=
  Pulse.retire m (descend p m (Pulse.tape m 0) q d x 0 0 0 (2*(m+1)+0))

def upward (p : Test m) (q d x : Bus m) :=
  let bits := emit [] (List.ofFn x)
  Pulse.retire m (ascend p m (Pulse.tape m 0) bits.1 q d ⟨⟨zero (m+1),0⟩,0,0⟩
    (2*(m+1)+2*bits.2+0))

theorem downward_eq (p : Test m) (q d : Bus m) (x : Bus (m+1)) :
    downward p q d x =
      ⟨down p (List.finRange m) q d x,[],[],Pulse.cost m+m*downFee m⟩ := by
  rw [downward,descend_eq,retire_boost,← Pulse.downward,zero_add,Pulse.downward_eq]
  <;> rfl

theorem upward_eq (p : Test m) (q d x : Bus m) :
    upward p q d x =
      ⟨up p (List.finRange m) q d x,[],[],Pulse.cost m+4*m+m*upFee m⟩ := by
  let bits := emit [] (List.ofFn x)
  change Pulse.retire m (ascend p m (Pulse.tape m 0) bits.1 q d ⟨⟨zero (m+1),0⟩,0,0⟩
    (2*(m+1)+2*bits.2+0)) = _
  rw [ascend_eq,retire_boost]
  change boost (Pulse.upward p q d x) (0+m*upFee m) = _
  rw [Pulse.upward_eq,zero_add] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.retire_boost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.downward_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.upward_eq
