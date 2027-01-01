import URMEmitMachine

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks marks_succ)

def pending : Phase → ℕ
  | .w12 => 12 | .w11 => 11 | .w10 => 10 | .w9 => 9
  | .w8 => 8 | .w7 => 7 | .w6 => 6 | .w5 => 5
  | .w4 => 4 | .w3 => 3 | .w2 => 2 | .w1 => 1
  | _ => 0

def level : Phase → ℕ
  | .done => 0
  | .first | .second _ | .third => 1
  | .liveL | .usedL => 4
  | .liveR _ | .usedR _ => 3
  | _ => 2

/-- A timer pop finances twelve writes. Each write spends five
units and creates a program bit worth four. -/
def rank (s : Frame) :=
  61*s.timer.live.length+4*s.code.live.length+5*pending s.pc+level s.pc

def space (s : Frame) :=
  cells s.timer+cells s.code+cells s.left+cells s.right+cells s.used+cells s.other

def budget (s : Frame) := space s+12*s.timer.live.length+pending s.pc

theorem decreases (s : Frame) (h : s.pc ≠ .done) :
    rank (tick s) < rank s ∧ budget (tick s) ≤ budget s := by
  obtain ⟨p,⟨t,f⟩,⟨z,g⟩,⟨l,i⟩,⟨r,j⟩,⟨u,k⟩,⟨v,n⟩,a,d,o,x,y,w⟩ := s
  cases p with
  | done => exact False.elim (h rfl)
  | build =>
    cases t <;> simp only [tick,fetch,write,move,gate,getBit,putBit,rank,pending,level,budget,
        if_true,Bool.false_eq_true,if_false,
        space,cells,List.length_cons,List.length_nil,List.length_tail] <;> constructor <;> omega
  | liveL =>
    cases l <;> simp only [tick,fetch,write,move,gate,getBit,putBit,rank,pending,level,budget,
        if_true,Bool.false_eq_true,if_false,
        space,cells,List.length_cons,List.length_nil,List.length_tail] <;> constructor <;> omega
  | liveR =>
    cases r <;> simp only [tick,fetch,write,move,gate,getBit,putBit,rank,pending,level,budget,
        if_true,Bool.false_eq_true,if_false,
        space,cells,List.length_cons,List.length_nil,List.length_tail] <;> constructor <;> omega
  | usedL =>
    cases u <;> simp only [tick,fetch,write,move,gate,getBit,putBit,rank,pending,level,budget,
        if_true,Bool.false_eq_true,if_false,
        space,cells,List.length_cons,List.length_nil,List.length_tail] <;> constructor <;> omega
  | usedR =>
    cases v <;> simp only [tick,fetch,write,move,gate,getBit,putBit,rank,pending,level,budget,
        if_true,Bool.false_eq_true,if_false,
        space,cells,List.length_cons,List.length_nil,List.length_tail] <;> constructor <;> omega
  | first | third =>
    cases z with
    | nil => simp only [tick,fetch,write,move,gate,getBit,putBit,rank,pending,level,budget,
        if_true,Bool.false_eq_true,if_false,
        space,cells,List.length_cons,List.length_nil,List.length_tail] <;> constructor <;> omega
    | cons b z => cases b <;> simp only [tick,fetch,write,move,gate,getBit,putBit,rank,pending,level,budget,
        if_true,Bool.false_eq_true,if_false,
        space,cells,List.length_cons,List.length_nil,List.length_tail] <;> constructor <;> omega
  | second a' =>
    cases z with
    | nil => cases a' <;> simp only [tick,fetch,write,move,gate,getBit,putBit,rank,pending,level,budget,
        if_true,Bool.false_eq_true,if_false,
        space,cells,List.length_cons,List.length_nil,List.length_tail] <;> constructor <;> omega
    | cons b z => cases a' <;> cases b <;> simp only [tick,fetch,write,move,gate,getBit,putBit,rank,pending,level,budget,
        if_true,Bool.false_eq_true,if_false,
        space,cells,List.length_cons,List.length_nil,List.length_tail] <;> constructor <;> omega
  | w12 | w11 | w10 | w9 | w8 | w7 | w6 | w5 | w4 | w3 | w2 | w1
  | differ | overlap | combine | invert | collect =>
    simp only [tick,fetch,write,move,gate,getBit,putBit,rank,pending,level,budget,
        if_true,Bool.false_eq_true,if_false,
        space,cells,List.length_cons,List.length_nil,List.length_tail] <;> constructor <;> omega

theorem peak (s : Frame) (i : ℕ) : space (after i s) ≤ budget s := by
  induction i generalizing s with
  | zero =>
    change space s ≤ space s+12*s.timer.live.length+pending s.pc
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  | succ i ih =>
    by_cases h : s.pc = .done
    · rw [after,show tick s = s by rw [tick,h]]
      exact ih s
    · exact (ih (tick s)).trans (decreases s h).2

def run (s : Frame) : Frame :=
  if h : s.pc = .done then s else run (tick s)
termination_by rank s
decreasing_by exact (decreases s h).1

theorem run_after (s : Frame) (i : ℕ) : run s = run (after i s) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [after,← ih]
    by_cases h : s.pc = .done
    · rw [show tick s = s by rw [tick,h]]
    · rw [run,dif_neg h]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.decreases
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.run_after
