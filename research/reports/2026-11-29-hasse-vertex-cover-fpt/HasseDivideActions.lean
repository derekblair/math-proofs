import HasseColumnActions
import HasseDivideTrace
import HasseTwos

/-! The comparator makes a second copy of the unchanged accumulator.
Its final failed read and its quotient push belong to a single label.
Subtraction has its own pair of scans, even when the quotient bit is zero. -/
namespace HasseCounting.Stack.Replay.Columns
open Batch HasseCounting.Stack.Mul

def verdict (q : Bool) := Actions.number [putDigit q,0]

def trialBit (e : Bool) (y z : List Bool) :=
  decide (value y ≤ bit e + 2*value z)

def subRow (q e : Bool) (y z : List Bool) :=
  bits y.length (bit e + 2*value z - bit q * value y)

theorem trialBit_eq (e : Bool) (y z : List Bool) (h : z.length = y.length) :
    trialBit e y z = Div.cmp e true y z := by
  apply Bool.eq_iff_iff.mpr
  rw [trialBit, decide_eq_true_eq, Div.cmp_eq e true y z h,
    show bit (!true) = 0 from rfl, Nat.add_zero]

theorem subRow_eq (e : Bool) (y z : List Bool) (h : z.length = y.length)
    (lt : value z < value y) (fit : 2*value y ≤ 2^y.length) :
    let q := Div.cmp e true y z
    subRow q e y z = Div.subtract q e y z := by
  obtain ⟨len,_,eq⟩ := Div.subtract_spec e y z h lt fit
  dsimp only [subRow]
  rw [← eq,Nat.add_sub_cancel,← len,bits_value]

def divWords : List Bool → List Bool → List Bool → List ℕ
  | [],_,_ => [5]
  | e :: x,y,z =>
    let q := trialBit e y z
    let r := subRow q e y z
    dispatchWord e :: ((scanWords y z z (verdict q) ++ scanWords y z r 5) ++ divWords x y r)

variable {K L : Type} [DecidableEq K] (s : Store K) (p : Program (Div.Reg K) L)
    (start : L) (test : Div.Check L) (back : Bool → Bool → L)
    (sub : Div.Check L) (rewind exit : L)

theorem compare_words (code : ∀ e a g, p (test e a g) = Div.compareCode test back e a g)
    (w x y z u v : List Bool) (e a g : Bool) (h : z.length = y.length) :
    let q := Div.cmp a g y z
    Follows p (some (test e a g)) (mem (Div.data s w) x y z u v) (some (back e q))
      (mem (Div.data s (q :: w)) x [] [] (y.reverse ++ u) (z.reverse ++ v))
      (forward y z z ++ [verdict q]) := by
  induction y generalizing z a g u v with
  | nil =>
    have : z = [] := by simpa using h
    subst z
    refine atLabel ?_ ?_
    · simp [code,Div.compareCode,execute,mem,Div.data,Div.cmp,Div.save_quotient]
    · rw [code]
      rfl
  | cons b y ih =>
    cases z with
    | nil => simp at h
    | cons d z =>
      simp only [List.reverse_cons,List.append_assoc,Div.cmp,
        forward,List.cons_append]
      refine beforeRest ?_ ?_ (ih z (b :: u) (d :: v) d (Div.choose a b g) (by simpa using h))
      · simp [code,Div.compareCode,execute,mem]
      · rw [code]
        rfl

theorem subtract_words (code : ∀ q a c, p (sub q a c) = Div.subtractCode sub rewind q a c)
    (w x y z u v : List Bool) (q a c : Bool) (h : z.length = y.length) :
    let r := digitPass q a c (y.map (!·)) z
    Follows p (some (sub q a c)) (mem (Div.data s w) x y z u v) (some rewind)
      (mem (Div.data s w) x [] [] (y.reverse ++ u) (r.reverse ++ v))
      (forward y z r ++ [5]) := by
  induction y generalizing z a c u v with
  | nil =>
    have : z = [] := by simpa using h
    subst z
    refine atLabel ?_ ?_
    · simp [code,Div.subtractCode,execute,mem,digitPass]
    · rw [code]
      rfl
  | cons b y ih =>
    cases z with
    | nil => simp at h
    | cons d z =>
      simp only [List.map_cons,digitPass,List.reverse_cons,List.append_assoc,
        forward,List.cons_append]
      refine beforeRest ?_ ?_ (ih z (b :: u) (sumBit a (q && !b) c :: v)
        d (carry a (q && !b) c) (by simpa using h))
      · simp [code,Div.subtractCode,execute,mem]
      · rw [code]
        rfl

theorem div_words (code : Div.Linked p start test back sub rewind exit)
    (x y z w : List Bool) (h : z.length = y.length)
    (lt : value z < value y) (fit : 2*value y ≤ 2^y.length) :
    let ans := Div.divide x y z w
    Follows p (some start) (mem (Div.data s w) x y z [] []) (some exit)
      (mem (Div.data s ans.1) [] y ans.2 [] []) (divWords x y z) := by
  induction x generalizing z w with
  | nil =>
    refine atLabel ?_ ?_
    · simp [code.enter,Div.dispatch,execute,mem,Div.divide]
    · rw [code.enter]
      rfl
  | cons e x ih =>
    let q := Div.cmp e true y z
    let r := Div.subtract q e y z
    obtain ⟨sz,less,_⟩ := Div.subtract_spec e y z h lt fit
    have a := compare_words s p test back code.check w x y z [] [] e e true h
    have b := rewind_words (Div.data s (q :: w)) p _ _ (code.resume e q) x y z h
    have c := subtract_words s p sub rewind code.update (q :: w) x y z [] [] q e q h
    have d := rewind_words (Div.data s (q :: w)) p _ _ code.again x y r sz
    simp only [List.append_nil] at a c
    have full := ((a.append b).append (c.append d)).append (ih r (q :: w) sz less)
    simp only [divWords,trialBit_eq e y z h,subRow_eq e y z h lt fit]
    refine beforeRest ?_ ?_ full
    · simp [code.enter,Div.dispatch,execute,mem]
    · rw [code.enter]
      rfl

end HasseCounting.Stack.Replay.Columns
