import HasseTimesTrace
import HasseDivision

/-! Reuse the two-stack rewind of multiplication after comparing
and again after subtracting. The quotient gets its own stack. -/
namespace HasseCounting.Stack.Div
open HasseCounting.Stack.Mul

abbrev Reg (K : Type) := Wire (Option K)

variable {K L : Type}

def data (s : Store K) (w : List Bool) : Store (Option K)
  | none => w
  | some i => s i

variable [DecidableEq K]

theorem save_quotient (s : Store K) (w x y z u v : List Bool) (b : Bool) :
    Function.update (mem (data s w) x y z u v) (.other none) (b :: w) =
      mem (data s (b :: w)) x y z u v := by
  funext j
  cases j with
  | other k => cases k <;> simp [Function.update,mem,data]
  | _ => simp [Function.update,mem]

abbrev Check (L : Type) := Bool → Bool → Bool → L

def dispatch (test : Check L) (exit : L) : Code (Reg K) L :=
  .take .factor fun
    | none => .jump exit
    | some e => .jump (test e e true)

def compareCode (test : Check L) (back : Bool → Bool → L)
    (e a g : Bool) : Code (Reg K) L :=
  .take .operand fun
    | none => .put (.other none) (a || g) (.jump (back e (a || g)))
    | some b => .take .acc fun
      | none => .halt
      | some d => .put .saved b (.put .result d (.jump (test e d (choose a b g))))

def subtractCode (sub : Check L) (rewind : L) (q a c : Bool) : Code (Reg K) L :=
  .take .operand fun
    | none => .jump rewind
    | some b => .take .acc fun
      | none => .halt
      | some d => .put .saved b (.put .result (sumBit a (q && !b) c)
          (.jump (sub q d (carry a (q && !b) c))))

variable (s : Store K) (p : Program (Reg K) L)
    (test : Check L) (back : Bool → Bool → L) (sub : Check L) (rewind : L)

theorem compare_trace (code : ∀ e a g, p (test e a g) = compareCode test back e a g)
    (w x y z u v : List Bool) (e a g : Bool) (h : z.length = y.length) :
    let q := cmp a g y z
    Trace p (some (test e a g)) (mem (data s w) x y z u v) (some (back e q))
      (mem (data s (q :: w)) x [] [] (y.reverse ++ u) (z.reverse ++ v)) (y.length+1) := by
  induction y generalizing z a g u v with
  | nil =>
    have : z = [] := by simpa using h
    subst z
    refine .step ?_ .refl
    simp [code,compareCode,execute,mem,data,cmp,save_quotient]
  | cons b y ih =>
    cases z with
    | nil => simp at h
    | cons d z =>
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,cmp]
      refine .step ?_ (ih z (b :: u) (d :: v) d (choose a b g) (by simpa using h))
      simp [code,compareCode,execute,mem]

theorem subtract_trace (code : ∀ q a c, p (sub q a c) = subtractCode sub rewind q a c)
    (w x y z u v : List Bool) (q a c : Bool) (h : z.length = y.length) :
    Trace p (some (sub q a c)) (mem (data s w) x y z u v) (some rewind)
      (mem (data s w) x [] [] (y.reverse ++ u)
        ((digitPass q a c (y.map (!·)) z).reverse ++ v)) (y.length+1) := by
  induction y generalizing z a c u v with
  | nil =>
    have : z = [] := by simpa using h
    subst z
    refine .step ?_ .refl
    simp [code,subtractCode,execute,mem,digitPass]
  | cons b y ih =>
    cases z with
    | nil => simp at h
    | cons d z =>
      simp only [List.map_cons,digitPass,List.reverse_cons,List.append_assoc,List.singleton_append]
      refine .step ?_ (ih z (b :: u) (sumBit a (q && !b) c :: v)
        d (carry a (q && !b) c) (by simpa using h))
      simp [code,subtractCode,execute,mem]

end HasseCounting.Stack.Div
