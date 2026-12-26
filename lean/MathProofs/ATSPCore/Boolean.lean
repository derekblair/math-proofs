import MathProofs.ATSPCore.Work

/-! A single Boolean instruction list shared by all inputs. Each
instruction prepends a bit to the register file. Operand zero is
hardwired false. Other local addresses count back from the newest
register. -/
namespace ATSPCore.Circuit

variable {I O : Type}

inductive Pin (I : Type)
  | low
  | input (i : I)
  | localBit (offset : ℕ)

def Pin.valid (n : ℕ) : Pin I → Prop
  | .localBit i => i < n
  | _ => True

def Pin.get (x : I → Bool) (r : List Bool) : Pin I → Bool
  | .low => false
  | .input i => x i
  | .localBit i => r[i]?.getD false

structure Instruction (I : Type) where
  a : Pin I
  b : Pin I
  table : Bool → Bool → Bool

def Instruction.run (i : Instruction I) (x : I → Bool) (r : List Bool) :=
  i.table (i.a.get x r) (i.b.get x r) :: r

/-- The tail runs first. No predecessor program is evaluated twice. -/
def execute (x : I → Bool) (ops : List (Instruction I)) :=
  ops.foldr (fun i r => i.run x r) []

def ordered : List (Instruction I) → Prop
  | [] => True
  | i::l => ordered l ∧ i.a.valid l.length ∧ i.b.valid l.length

lemma registers (x : I → Bool) (l : List (Instruction I)) :
    (execute x l).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa [execute,Instruction.run] using ih

structure Net (I O : Type) where
  ops : List (Instruction I)
  read : O → Pin I
  ok : ordered ops
  valid : ∀ o, (read o).valid ops.length

def Net.run (c : Net I O) (x : I → Bool) :=
  let r := execute x c.ops
  fun o => (c.read o).get x r

end ATSPCore.Circuit
