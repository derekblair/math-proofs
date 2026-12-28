import URMIndexSearch
import URMIndexDrain

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns OperandTape Linker Selector Sequential
open JobTape (executeArg pushTask pushArg_eq words)
variable {w h n m : ℕ}

/-- Keep the job work separate. The old result and the table price
are observations of the same run. -/
structure Finish (w h n m : ℕ) where
  jobs : JobTape.Result w h n m
  rest : List Bool
  cost : ℕ

def release (z : Store w h n m) (c : ℕ) : Finish w h n m :=
  let r := drain w h n m z.bits
  ⟨⟨⟨⟨z.buf,r.rows⟩,z.gates⟩,c⟩,r.rest,z.cost+r.cost⟩

def update (z : Store w h n m) (s : Buffer w h n m) := {z with buf := s}

/-- The two job stacks use their original opcodes. The loop carries
only a bit stack for the table until the final stop. In particular
two successive insertions never unpack the intervening table. -/
def run : List Bool → List Bool → Store w h n m → Operand w h n m → ℕ → Finish w h n m
  | false::_, _, z, _, c => release z (c+3)
  | true::a::d::ops, keys, z, y, c =>
    if a || d then
      let f := getWord (argWidth w h n m) ops [] [] (c+9)
      let x := (Sequential.fetch (argLayout w h n m) f.bits).value
      let u := executeArg a d z.buf x y
      run f.pos.live keys (update z u.1) u.2 f.cost
    else
      let k := Spool.turn false keys [] (c+9)
      let t := search z.buf y z.bits k.out [] z.gates z.cost
      run ops k.rest t (JobTape.blank w h n m) k.cost
  | _, _, z, _, c => release z c
termination_by ops _ _ _ _ => ops.length
decreasing_by
  all_goals
    first
    | exact JobTape.opcode_shorter _ _ _ _ _
    | simp only [List.length_cons] <;> omega

theorem run_task (j : Linker.Task w h n m) (p : JobTape.Code) (keys : List Bool)
    (z : Store w h n m) (x : Operand w h n m) (c : ℕ) :
    let q := pushTask j p
    let a := perform z.buf j
    run q.bits keys z x (q.work+c) =
      run p.bits keys (update z a.1) a.2 (p.work+c+words j*JobTape.unit w h n m) := by
  induction j generalizing p with
  | use y =>
    simp only [pushTask,pushArg_eq,perform,words,one_mul,JobTape.unit]
    rw [run,if_pos (by decide : (true || false) = true)]
    simp only [get_record,decode_arg,executeArg,if_pos (rfl : true = true),Bool.false_eq_true,if_false]
    congr 1 <;> omega
  | skip e y =>
    simp only [pushTask,pushArg_eq,perform,words,one_mul,JobTape.unit]
    rw [run,if_pos (by decide : (true || true) = true)]
    simp only [get_record,decode_arg,executeArg,if_pos (rfl : true = true)]
    congr 1 <;> omega
  | times y j ih =>
    simp only [pushTask,ih,perform,words,Nat.succ_mul,pushArg_eq]
    rw [run,if_pos (by decide : (false || true) = true)]
    simp only [get_record,decode_arg,executeArg,Bool.false_eq_true,if_false,update,JobTape.unit]
    congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.run_task
