import URMJobCode

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
open Returns OperandTape Linker Selector Sequential
variable {w h n m : ℕ}

structure Result (w h n m : ℕ) where
  out : Output (Pool w h n m)
  work : ℕ

def blank (w h n m : ℕ) := register w n m (zero h)

def executeArg (a d : Bool) (s : Buffer w h n m) (x y : Operand w h n m) :=
  if a then
    if d then appendOp s true false x x else (s,x)
  else appendOp s false false x y

def replaceBuf (z : Output (Pool w h n m)) (s : Buffer w h n m) :
    Output (Pool w h n m) := ⟨⟨s,z.value.rows⟩,z.gates⟩

theorem opcode_shorter (k : ℕ) (ops : List Bool) (a d : Bool) (c : ℕ) :
    (getWord k ops [] [] c).pos.live.length < (true::a::d::ops).length := by
  have h := getWord_shorter k ops [] [] c
  simp only [List.length_cons]
  omega

/-- At PLACE, reverse the next key onto a plain buffer and charge
the insertion's comparison gates. The working operand is overwritten
at the start of each task. No code length or number of tasks is read. -/
def play : List Bool → List Bool → Output (Pool w h n m) → Operand w h n m → ℕ → Result w h n m
  | false::_, _, z, _, c => ⟨z,c+3⟩
  | true::a::d::ops, keys, z, y, c =>
    if a || d then
      let f := getWord (argWidth w h n m) ops [] [] (c+9)
      let x := (Sequential.fetch (argLayout w h n m) f.bits).value
      let u := executeArg a d z.value.buf x y
      play f.pos.live keys (replaceBuf z u.1) u.2 f.cost
    else
      let k := Spool.turn false keys [] (c+9)
      let t := placeBits z.value.buf k.out y z.value.rows
      play ops k.rest ⟨t.value,z.gates+t.gates⟩ (blank w h n m) k.cost
  | _, _, z, _, c => ⟨z,c⟩
termination_by ops _ _ _ _ => ops.length
decreasing_by
  all_goals
    first
    | exact opcode_shorter _ _ _ _ _
    | simp only [List.length_cons] <;> omega

/-- Reading a complete task performs the same sequence of appends
as the recursive linker, including its register clock and gate count. -/
theorem play_task (j : Linker.Task w h n m) (p : Code) (keys : List Bool)
    (z : Output (Pool w h n m)) (x : Operand w h n m) (c : ℕ) :
    let q := pushTask j p
    let a := perform z.value.buf j
    play q.bits keys z x (q.work+c) =
      play p.bits keys (replaceBuf z a.1) a.2 (p.work+c+words j*unit w h n m) := by
  induction j generalizing p with
  | use y =>
    simp only [pushTask,pushArg_eq,perform,words,one_mul,unit]
    rw [play,if_pos (by decide : (true || false) = true)]
    simp only [get_record,decode_arg,executeArg,if_pos (rfl : true = true),if_true,Bool.false_eq_true,if_false]
    congr 1 <;> omega
  | skip e y =>
    simp only [pushTask,pushArg_eq,perform,words,one_mul,unit]
    rw [play,if_pos (by decide : (true || true) = true)]
    simp only [get_record,decode_arg,executeArg,if_pos (rfl : true = true),if_true]
    congr 1 <;> omega
  | times y j ih =>
    simp only [pushTask,ih,perform,words,Nat.succ_mul,pushArg_eq]
    rw [play,if_pos (by decide : (false || true) = true)]
    simp only [get_record,decode_arg,executeArg,Bool.false_eq_true,if_false,replaceBuf,unit]
    congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.opcode_shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.play_task
