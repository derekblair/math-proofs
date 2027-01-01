import URMMemoryUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
/-- Logical reference stream only. The controller does not receive
a natural address, an operation list or its length. -/
def burst (w : Bool) : ℕ → List Bool → List Access
  | _, [] => []
  | i, x::xs => ⟨i,w,w && x⟩ :: burst w (i+1) xs

def ramp : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, n+1 => i + ramp (i+1) n

theorem burst_size (w : Bool) (i : ℕ) (xs : List Bool) :
    (burst w i xs).length = xs.length ∧ distance (burst w i xs) = ramp i xs.length := by
  induction xs generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (i+1)
    simp only [burst,List.length_cons,distance,a,b,ramp,and_self]

theorem ramp_eq (i n : ℕ) : 2*ramp i n + n = 2*i*n + n*n := by
  induction n generalizing i with
  | zero => simp [ramp]
  | succ n ih =>
    rw [ramp,mul_add]
    have h := ih (i+1)
    rw [show 2*(i+1)*n = 2*i*n+2*n by ring] at h
    rw [show 2*i*(n+1)+(n+1)*(n+1) = 2*i*n+2*i+n*n+2*n+1 by ring]
    omega

theorem chain {a b c x y : List Bool} {s t : List Access}
    (h : Trace a s b x) (g : Trace b t c y) : Trace a (s ++ t) c (x ++ y) := by
  induction h with
  | done => exact g
  | @step l bit r op ops dst out addr next ih =>
    exact Trace.step l bit r op addr (ih g)

/-- Start at the end of an arbitrary occupied prefix. An entire
blank interval is overwritten, leaving both margins intact. -/
theorem deposit (xs l r : List Bool) :
    Trace (l ++ (List.replicate xs.length false ++ r)) (burst true l.length xs)
      (l ++ (xs ++ r)) (List.replicate xs.length false) := by
  induction xs generalizing l with
  | nil => exact Trace.done _
  | cons x xs ih =>
    have t := ih (l ++ [x])
    simp only [List.length_append,List.length_cons,List.length_nil,List.append_assoc,List.singleton_append] at t
    simp only [List.length_cons,List.replicate_succ,List.cons_append,burst]
    exact Trace.step l false (List.replicate xs.length false ++ r) ⟨l.length,true,true && x⟩ rfl t

theorem collect (xs l r : List Bool) :
    Trace (l ++ (xs ++ r)) (burst false l.length xs) (l ++ (xs ++ r)) xs := by
  induction xs generalizing l with
  | nil => exact Trace.done _
  | cons x xs ih =>
    have t := ih (l ++ [x])
    simp only [List.length_append,List.length_cons,List.length_nil,List.append_assoc,List.singleton_append] at t
    rw [List.cons_append,burst]
    exact Trace.step l x (xs ++ r) ⟨l.length,false,false && x⟩ rfl t

def schedule (xs : List Bool) := burst true 0 xs ++ burst false 0 xs

theorem schedule_trace (xs : List Bool) :
    Trace (List.replicate xs.length false) (schedule xs) xs
      (List.replicate xs.length false ++ xs) := by
  simpa only [List.nil_append,List.append_nil,List.length_nil,schedule] using
    chain (deposit xs [] []) (collect xs [] [])

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.burst_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.ramp_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.chain
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.deposit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.collect
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.schedule_trace
