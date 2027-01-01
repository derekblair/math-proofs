import URMOperandRead
import URMSpoolBits
import URMStreamTagLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
open Returns OperandTape Linker Selector Sequential
variable {w h n m : ℕ}

/-- A nonzero instruction starts with one and has two more bits,
in pop order. 00 inserts, 01 multiplies, 10 loads and 11 skips.
Only the last three have a fixed word. -/
structure Code where
  bits : List Bool
  work : ℕ

def place (p : Code) : Code := ⟨true::false::false::p.bits,p.work+6⟩

/-- Reserve two tests to distinguish the three task constructors.
The operand is delivered in forward order before its opcode. -/
def pushArg (a d : Bool) (x : Operand w h n m) (p : Code) : Code :=
  let z := putWord (record (argLayout w h n m) x) ⟨p.bits,[]⟩ (p.work+2)
  ⟨true::a::d::z.1.live,z.2+6⟩

theorem pushArg_eq (a d : Bool) (x : Operand w h n m) (p : Code) :
    pushArg a d x p =
      ⟨true::a::d::((record (argLayout w h n m) x).reverse ++ p.bits),
        p.work+8+2*argWidth w h n m⟩ := by
  simp only [pushArg,putWord_eq,record,List.length_ofFn]
  congr 1 <;> omega

/-- Prepend the outer multiplier before descending. The first
operation seen on return will always be a load or a skip. -/
def pushTask : Linker.Task w h n m → Code → Code
  | .use x, p => pushArg true false x p
  | .skip e y, p => pushArg true true (edgeArg h e y) p
  | .times x j, p => pushTask j (pushArg false true x p)

def words : Linker.Task w h n m → ℕ
  | .use _ | .skip _ _ => 1
  | .times _ j => words j + 1

def unit (w h n m : ℕ) := 17+4*argWidth w h n m

theorem pushTask_size (j : Linker.Task w h n m) (p : Code) :
    (pushTask j p).bits.length = p.bits.length + words j * (3+argWidth w h n m) := by
  induction j generalizing p <;>
    simp_all only [pushTask,pushArg_eq,words,List.length_cons,List.length_append,
      List.length_reverse,record,List.length_ofFn,one_mul,Nat.succ_mul] <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.pushArg_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.pushTask_size
