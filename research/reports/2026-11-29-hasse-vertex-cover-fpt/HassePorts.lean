import HasseStackCode

/-! The input and output protocol. The unary header goes to its
own stack, leaving the matrix on the source stack. The body returns
a possibly zero-padded big-endian integer. The final scan skips
padding and reverses the digits onto the output stack. -/
namespace HasseCounting.Stack
open HasseVertexCoverFPT

inductive Port (K : Type)
  | source | size | value | output | work (k : K)
  deriving DecidableEq, Fintype

inductive Label (L : Type)
  | header | body (l : L) | trim | copy
  deriving Fintype

variable {K L : Type}

def slots (src size value out : List Bool) : Store (Port K)
  | .source => src
  | .size => size
  | .value => value
  | .output => out
  | .work _ => []

variable [DecidableEq K]

@[simp] theorem set_source (a b c d z : List Bool) :
    Function.update (slots (K := K) a b c d) .source z = slots z b c d := by
  funext i
  cases i <;> simp [Function.update,slots]

@[simp] theorem set_size (a b c d z : List Bool) :
    Function.update (slots (K := K) a b c d) .size z = slots a z c d := by
  funext i
  cases i <;> simp [Function.update,slots]

@[simp] theorem set_value (a b c d z : List Bool) :
    Function.update (slots (K := K) a b c d) .value z = slots a b z d := by
  funext i
  cases i <;> simp [Function.update,slots]

@[simp] theorem set_output (a b c d z : List Bool) :
    Function.update (slots (K := K) a b c d) .output z = slots a b c z := by
  funext i
  cases i <;> simp [Function.update,slots]

abbrev Body (K L : Type) := L → Code (Port K) (Label L)

def framed (entry : L) (p : Body K L) : Program (Port K) (Label L)
  | .header => .take .source fun
    | some true => .put .size true (.jump .header)
    | some false => .jump (.body entry)
    | none => .halt
  | .body l => p l
  | .trim => .take .value fun
    | some false => .jump .trim
    | some true => .put .output true (.jump .copy)
    | none => .halt
  | .copy => .take .value fun
    | some b => .put .output b (.jump .copy)
    | none => .halt

variable (entry : L) (p : Body K L)

theorem split_header (n : ℕ) (bits acc : List Bool) :
    Trace (framed entry p) (some .header) (slots (List.replicate n true ++ false :: bits) acc [] [])
      (some (.body entry)) (slots bits (List.replicate n true ++ acc) [] []) (n+1) := by
  induction n generalizing acc with
  | zero =>
    refine .step ?_ .refl
    simp [framed,execute,slots]
  | succ n ih =>
    have e : List.replicate (n+1) true ++ acc = List.replicate n true ++ true :: acc := by
      simp [List.replicate_add,List.append_assoc]
    rw [e,List.replicate_succ,List.cons_append]
    refine .step ?_ (ih (true :: acc))
    simp [framed,execute,slots]

theorem copy_bits (l acc : List Bool) :
    Trace (framed entry p) (some .copy) (slots [] [] l acc)
      none (slots [] [] [] (l.reverse ++ acc)) (l.length+1) := by
  induction l generalizing acc with
  | nil =>
    refine .step ?_ .refl
    simp [framed,execute,slots]
  | cons b l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine .step ?_ (ih (b :: acc))
    simp [framed,execute,slots]

end HasseCounting.Stack
