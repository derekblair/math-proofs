import HasseColumnActions
import HasseTwos

/-! A whole ripple by one shift and addition. Read both chronological
scans from the three words, without executing the carry state machine. -/
namespace HasseCounting.Stack.Replay.Columns
open Batch HasseCounting.Stack.Mul

def addRow (e : Bool) (y z : List Bool) :=
  bits y.length (bit e * value y + 2 * value z)

theorem addRow_eq (e : Bool) (y z : List Bool) (h : z.length = y.length) :
    addRow e y z = digit e y z := by
  obtain ⟨len,q,eq⟩ := digit_step e y z h
  have small := Div.word_lt (digit e y z)
  rw [len] at small
  have val : value (addRow e y z) = value (digit e y z) := by
    rw [addRow,value_bits,eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  have size : (addRow e y z).length = (digit e y z).length := by
    rw [addRow,bits_length,len]
  exact (bits_value (addRow e y z)).symm.trans (by rw [size,val,bits_value])

def mulWords : List Bool → List Bool → List Bool → List ℕ
  | [],_,_ => [5]
  | e :: x,y,z =>
    let r := addRow e y z
    dispatchWord e :: (scanWords y z r 5 ++ mulWords x y r)

variable {K L : Type} [DecidableEq K] (s : Store K) (p : Program (Wire K) L)
  (start : L) (feed : Bool → Bool → Bool → L) (rewind exit : L)

theorem feed_words (code : ∀ e a c, p (feed e a c) = column feed rewind e a c)
    (x y z u v : List Bool) (e a c : Bool) (h : z.length = y.length) :
    let r := digitPass e a c y z
    Follows p (some (feed e a c)) (mem s x y z u v) (some rewind)
      (mem s x [] [] (y.reverse ++ u) (r.reverse ++ v)) (forward y z r ++ [5]) := by
  induction y generalizing z a c u v with
  | nil =>
    have : z = [] := by simpa using h
    subst z
    refine atLabel ?_ ?_
    · simp [code,column,execute,mem,digitPass]
    · rw [code] <;> rfl
  | cons b y ih =>
    cases z with
    | nil => simp at h
    | cons d z =>
      simp only [digitPass,List.reverse_cons,List.append_assoc,List.singleton_append,
        forward,List.cons_append]
      refine beforeRest ?_ ?_ (ih z (b :: u) (sumBit a (e && b) c :: v)
        d (carry a (e && b) c) (by simpa using h))
      · simp [code,column,execute,mem]
      · rw [code] <;> rfl

/-- From the first factor dispatch through its final failed read. -/
theorem mul_words (enter : p start = next feed exit)
    (step : ∀ e a c, p (feed e a c) = column feed rewind e a c)
    (back : p rewind = restore rewind start)
    (x y z : List Bool) (h : z.length = y.length) :
    Follows p (some start) (mem s x y z [] []) (some exit)
      (mem s [] y (product x y z) [] []) (mulWords x y z) := by
  induction x generalizing z with
  | nil =>
    refine atLabel ?_ ?_
    · simp [enter,next,execute,mem,product]
    · rw [enter] <;> rfl
  | cons e x ih =>
    have sz := (digit_step e y z h).1
    have f := feed_words s p feed rewind step x y z [] [] e false false h
    simp only [List.append_nil] at f
    have g := rewind_words s p start rewind back x y (digit e y z) sz
    simp only [mulWords,addRow_eq e y z h]
    refine beforeRest ?_ ?_ ((f.append g).append (ih _ sz))
    · simp [enter,next,execute,mem]
    · rw [enter] <;> rfl

end HasseCounting.Stack.Replay.Columns
