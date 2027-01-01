import HassePorts

/-! Exact step counts through binary readout, including an empty
digit list for zero and arbitrary leading zero padding. -/
namespace HasseCounting.Stack
open HasseVertexCoverFPT

theorem leading (x : ℕ) : (encodeCount x).reverse.head? ≠ some false := by
  by_cases h : x = 0
  · simp [h,encodeCount]
  have ne : Nat.digits 2 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h
  have m := Nat.digits_lt_base (by decide : 1 < 2) (List.getLast_mem ne)
  have nz := Nat.getLast_digit_ne_zero 2 h
  have d : (Nat.digits 2 x).getLast ne = 1 := by omega
  simp [encodeCount,List.getLast?_eq_some_getLast ne,d]

variable {K L : Type} [DecidableEq K] (entry : L) (p : Body K L)

theorem trim_bits (l : List Bool) (ok : l.head? ≠ some false) :
    Trace (framed entry p) (some .trim) (slots [] [] l [])
      none (slots [] [] [] l.reverse) (l.length+1) := by
  cases l with
  | nil =>
    refine .step ?_ .refl
    simp [framed,execute,slots]
  | cons b l =>
    cases b with
    | false => exact False.elim (ok rfl)
    | true =>
      rw [List.reverse_cons]
      refine .step ?_ (copy_bits entry p l [true])
      simp [framed,execute,slots]

theorem emit (x pad : ℕ) :
    Trace (framed entry p) (some .trim)
      (slots [] [] (List.replicate pad false ++ (encodeCount x).reverse) [])
      none (slots [] [] [] (encodeCount x)) ((encodeCount x).length+1+pad) := by
  induction pad with
  | zero => simpa using trim_bits entry p _ (leading x)
  | succ pad ih =>
    refine .step ?_ ih
    simp [List.replicate_succ,framed,execute,slots]

def comparisonBits (I : Input) := (List.ofFn fun i : Fin I.n => List.ofFn (I.ltTable i)).flatten

def start (I : Input) : Store (Port K) :=
  slots (comparisonBits I) (List.replicate I.n true) [] []

noncomputable def finish (I : Input) (pad : ℕ) : Store (Port K) :=
  slots [] [] (List.replicate pad false ++ (encodeCount (count I)).reverse) []

theorem wrap (I : Input) (pad n : ℕ)
    (h : Trace (framed entry p) (some (.body entry)) (start I)
      (some .trim) (finish I pad) n) :
    Trace (framed entry p) (some .header) (slots (encodeInput I) [] [] [])
      none (slots [] [] [] (encodeCount (count I)))
      ((encodeCount (count I)).length+1+pad+(n+(I.n+1))) := by
  have a := split_header entry p I.n (comparisonBits I) []
  rw [List.append_nil] at a
  rw [encodeInput,List.append_assoc,List.singleton_append]
  exact (a.append h).append (emit entry p _ _)

end HasseCounting.Stack
