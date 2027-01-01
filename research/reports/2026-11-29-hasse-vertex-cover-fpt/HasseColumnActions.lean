import HasseAffineLog
import HasseTimesTrace

/-! The three bits read from the operand, old accumulator and new
accumulator determine a forward instruction and its matching rewind.
The rewind visits the columns in the opposite order. -/
namespace HasseCounting.Stack.Replay.Columns
open Actions Batch HasseCounting.Stack.Mul

def putDigit (b : Bool) : Fin 5 := if b then 4 else 3

def dispatchWord (b : Bool) := number [popDigit (some b)]

def cell (b d v : Bool) :=
  number [putDigit v,putDigit b,popDigit (some d),popDigit (some b)]

def forward : List Bool → List Bool → List Bool → List ℕ
  | b :: y,d :: z,v :: r => cell b d v :: forward y z r
  | _,_,_ => []

def scanWords (y z r : List Bool) (last : ℕ) :=
  (forward y z r ++ [last]) ++ (forward y.reverse r.reverse r.reverse ++ [5])

variable {K L : Type} [DecidableEq K]

theorem atLabel {p : Program K L} {a b : L} {s t : Store K} {n : ℕ}
    (step : execute (p a) s = (some b,t)) (mark : stamp (p a) s = n) :
    Follows p (some a) s (some b) t [n] := by
  rw [← mark]
  exact follows_one (ds := actions (p a) s) ⟨step,rfl⟩

theorem beforeRest {p : Program K L} {a b c : L} {s t u : Store K} {n : ℕ} {ns : List ℕ}
    (step : execute (p a) s = (some b,t)) (mark : stamp (p a) s = n)
    (rest : Follows p (some b) t (some c) u ns) :
    Follows p (some a) s (some c) u (n :: ns) :=
  (atLabel (p := p) (a := a) step mark).append rest

variable (s : Store K) (p : Program (Wire K) L) (start rewind : L)

/-- Rewinding reads the saved operand and the *new* digit. -/
theorem backward (code : p rewind = Mul.restore rewind start)
    (x y z u v : List Bool) (h : v.length = u.length) :
    Follows p (some rewind) (mem s x y z u v) (some start)
      (mem s x (u.reverse ++ y) (v.reverse ++ z) [] []) (forward u v v ++ [5]) := by
  induction u generalizing v y z with
  | nil =>
    have : v = [] := by simpa using h
    subst v
    refine atLabel ?_ ?_
    · simp [code,Mul.restore,execute,mem]
    · rw [code]
      rfl
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons d v =>
      simp only [List.reverse_cons,List.append_assoc,forward,List.cons_append]
      refine beforeRest ?_ ?_ (ih (b :: y) (d :: z) v (by simpa using h))
      · simp [code,Mul.restore,execute,mem]
      · rw [code]
        rfl

theorem rewind_words (code : p rewind = Mul.restore rewind start)
    (x y r : List Bool) (h : r.length = y.length) :
    Follows p (some rewind) (mem s x [] [] y.reverse r.reverse) (some start)
      (mem s x y r [] []) (forward y.reverse r.reverse r.reverse ++ [5]) := by
  have path := backward s p start rewind code x [] [] y.reverse r.reverse (by simpa using h)
  simpa only [List.reverse_reverse,List.append_nil] using path

end HasseCounting.Stack.Replay.Columns
