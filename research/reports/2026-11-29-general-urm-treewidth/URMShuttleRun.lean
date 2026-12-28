import URMShuttleOrder

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
open Forest.Stream.Returns (Head putBit getBit)

/-- Report the two counters, without inspecting either one in a branch. -/
def run (o : Mode) (s : Frame) (j p : ℕ) : Frame × ℕ × ℕ :=
  match go : step o s with
  | none => (s,j,p)
  | some (q,v) => run o v (j+1) (p+q)
termination_by rank o s
decreasing_by exact step_lt go

theorem Path.run_eq {o : Mode} {x y : Frame} {j p : ℕ}
    (tr : Path o x j p y) (stop : step o y = none) (i q : ℕ) :
    run o x i q = (y,i+j,q+p) := by
  revert i q
  revert stop
  induction tr with
  | nil =>
    intro stop i q
    rw [run]
    simp only [stop,add_zero]
  | cons go _ ih =>
    intro stop i q
    rw [run]
    simp only [go]
    rw [ih stop,add_assoc,add_assoc]

theorem run_pair (o : Mode) (l r : Head) (k : List Bool) (c : Bool) :
    let v := pairHeads o l r k c
    run o (start l r k c) 0 0 = (finish v,(6+gates o)*l.live.length+2,v.work) := by
  simpa only [zero_add] using (pair_path o l r k c).run_eq rfl 0 0

def carry : Point → Bool
  | .done c => c
  | _ => false

def pass (o : Mode) (l r : Head) (k : List Bool) (c : Bool) : Out :=
  let z := run o (start l r k c) 0 0
  ⟨z.1.left,z.1.right,z.1.temp,carry z.1.pc,z.2.2⟩

theorem pass_eq (o : Mode) (l r : Head) (k : List Bool) (c : Bool) :
    pass o l r k c = pairHeads o l r k c := by
  rw [pass,run_pair] <;> rfl

def word (o : Mode) (x y : List Bool) (c : Bool) : Word :=
  let v := pass o ⟨x,[]⟩ ⟨y,[]⟩ [] c
  ⟨v.left.live,v.carry,v.work⟩

theorem word_eq (o : Mode) (x y : List Bool) (c : Bool) :
    word o x y c = pair o x y c := by
  rw [word,pass_eq] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.Path.run_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.run_pair
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.pass_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.word_eq
