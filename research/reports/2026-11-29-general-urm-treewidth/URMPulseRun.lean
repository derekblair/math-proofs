import URMPulseUp

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
open Routing HeadTape
variable {m : ℕ} {α : Type}

def retire (m : ℕ) (z : Trace α) : Trace α :=
  let f := release (2*m+1) z.marks 0
  ⟨z.result,f.1,z.target,z.extra+f.2⟩

def downward (p : Test m) (q d : Bus m) (x : Bus (m+1)) :=
  retire m (descendBits p m (tape m 0) q d x 0 0 0 (2*(m+1)))

def upward (p : Test m) (q d x : Bus m) :=
  let bits := emit [] (List.ofFn x)
  retire m (ascendBits p m (tape m 0) bits.1 q d ⟨⟨zero (m+1),0⟩,0,0⟩ (2*(m+1)+2*bits.2))

def cost (m : ℕ) := (11*m+2)*m+6*m+4

theorem downward_eq (p : Test m) (q d : Bus m) (x : Bus (m+1)) :
    downward p q d x = ⟨down p (List.finRange m) q d x,[],[],cost m⟩ := by
  have a := descend_eq p (List.finRange m) 0 (ordered_range m) q d x 0 0 0 (2*(m+1))
  have b := Forward.unrank_eq p (List.finRange m) q d x
  unfold Forward.unrank at b
  simp only [List.length_finRange,zero_add,b] at a
  simp only [downward,retire,a,finish,cost,roundFee]
  <;> congr 1 <;> ring

theorem upward_eq (p : Test m) (q d x : Bus m) :
    upward p q d x = ⟨up p (List.finRange m) q d x,[],[],cost m+4*m⟩ := by
  have a := ascend_eq p x (List.finRange m) 0 (ordered_range m) q d
    ⟨⟨zero (m+1),0⟩,0,0⟩ (2*(m+1)+2*m)
  have b := Forward.rank_eq p (List.finRange m) q d x
  unfold Forward.rank at b
  simp only [List.length_finRange,zero_add,b,order_bits] at a
  simp only [upward,emit_spec,List.length_ofFn,List.append_nil,retire,a,finish,cost,roundFee]
  <;> congr 1 <;> ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.downward_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.upward_eq
