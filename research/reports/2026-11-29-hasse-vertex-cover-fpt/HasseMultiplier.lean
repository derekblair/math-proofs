import HasseProduct
import HasseStackCode

/-! Five Boolean stacks suffice for a multiplication. Two scratch
stacks reverse the multiplicand and the outgoing digits. Rewinding
restores the multiplicand and makes the accumulator little-endian.
The remaining stacks are arbitrary and are preserved. -/
namespace HasseCounting.Stack.Mul

inductive Wire (K : Type)
  | factor | operand | acc | saved | result | other (k : K)
  deriving DecidableEq, Fintype

variable {K L : Type}

def mem (s : Store K) (x y z u v : List Bool) : Store (Wire K)
  | .factor => x
  | .operand => y
  | .acc => z
  | .saved => u
  | .result => v
  | .other k => s k

variable [DecidableEq K] (s : Store K) (x y z u v t : List Bool)

@[simp] theorem write_factor :
    Function.update (mem s x y z u v) .factor t = mem s t y z u v := by
  funext k
  cases k <;> simp [mem,Function.update]

@[simp] theorem write_operand :
    Function.update (mem s x y z u v) .operand t = mem s x t z u v := by
  funext k
  cases k <;> simp [mem,Function.update]

@[simp] theorem write_acc :
    Function.update (mem s x y z u v) .acc t = mem s x y t u v := by
  funext k
  cases k <;> simp [mem,Function.update]

@[simp] theorem write_saved :
    Function.update (mem s x y z u v) .saved t = mem s x y z t v := by
  funext k
  cases k <;> simp [mem,Function.update]

@[simp] theorem write_result :
    Function.update (mem s x y z u v) .result t = mem s x y z u t := by
  funext k
  cases k <;> simp [mem,Function.update]

def next (feed : Bool → Bool → Bool → L) (exit : L) : Code (Wire K) L :=
  .take .factor fun
    | none => .jump exit
    | some e => .jump (feed e false false)

def column (feed : Bool → Bool → Bool → L) (rewind : L)
    (e a c : Bool) : Code (Wire K) L :=
  .take .operand fun
    | none => .jump rewind
    | some b => .take .acc fun
      | none => .halt
      | some d => .put .saved b (.put .result (sumBit a (e && b) c)
          (.jump (feed e d (carry a (e && b) c))))

def restore (rewind start : L) : Code (Wire K) L :=
  .take .saved fun
    | none => .jump start
    | some b => .take .result fun
      | none => .halt
      | some d => .put .operand b (.put .acc d (.jump rewind))

end HasseCounting.Stack.Mul
