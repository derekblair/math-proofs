import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.IntervalCases
set_option autoImplicit false

namespace EGWheel

abbrev Label := Fin 4
abbrev Word := List Label

def face (x : Label) : Nat :=
  match x.val with | 0 => 5 | 1 => 6 | 2 => 7 | _ => 31

def price (d : Nat) (x : Label) : Int :=
  let i := x.val
  match d with
  | 5 => if i = 0 then 0 else if i = 1 then -34 else if i = 2 then -24 else -54
  | 6 => if i = 0 then 34 else if i = 1 then 0 else if i = 2 then 17 else -54
  | _ => if i = 0 then 24 else if i = 1 then -17 else if i = 2 then 0 else 22

def charge (d : Nat) (w : Word) : Int :=
  164 * (6 - (d : Int)) + (w.map (price d)).sum

def forbidden (x : Nat) : Bool := x == 8 || x == 16 || x == 32

def weight (w : Word) (i : Nat) : Nat :=
  face (w.getD (i % w.length) 0) - 2

def rimLength (w : Word) (start count : Nat) : Nat :=
  2 + ((List.range count).map (fun j => weight w (start+j))).sum

def rimBad (w : Word) : Bool :=
  (List.range w.length).any fun start =>
    (List.range (w.length-1)).any fun r => forbidden (rimLength w start (r+1))

def centralLength (w : Word) (m : Nat) : Nat :=
  let is := List.range w.length
  w.length + (is.map (fun i => if m.testBit i then weight w i else 0)).sum -
    2 * ((is.filter fun i => m.testBit i && m.testBit ((i+1) % w.length)).length)

def centralBad (w : Word) : Bool :=
  (List.range (2^w.length)).any fun m => forbidden (centralLength w m)

def cert (d : Nat) (w : Word) : Bool :=
  decide (charge d w ≤ -6) || rimBad w || centralBad w

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => [0,1,2,3].flatMap fun a => (words n).map (List.cons a)

theorem mem_words (w : Word) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    simp only [List.length_cons, words, List.mem_flatMap, List.mem_map]
    refine ⟨a, ?_, w, ih, rfl⟩
    have h : a.val < 4 := a.isLt
    interval_cases v : a.val
    · have e : a = 0 := Fin.ext v
      simp [e]
    · have e : a = 1 := Fin.ext v
      simp [e]
    · have e : a = 2 := Fin.ext v
      simp [e]
    · have e : a = 3 := Fin.ext v
      simp [e]

theorem sound {d : Nat} {w : Word} (hc : cert d w = true)
    (hr : rimBad w = false) (hs : centralBad w = false) :
    charge d w ≤ -6 := by
  simpa [cert,hr,hs] using hc

theorem everyLabel (a : Label) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have h : a.val < 4 := a.isLt
  interval_cases v : a.val
  · exact Or.inl (Fin.ext v)
  · exact Or.inr (Or.inl (Fin.ext v))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext v)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext v)))

theorem coveredLength {d n : Nat}
    (h : ∀ a b : Label, ((words n).all fun w => cert d (a::b::w)) = true)
    {w : Word} (hw : w.length = n+2) : cert d w = true := by
  cases w with
  | nil => simp at hw
  | cons a tail =>
    cases tail with
    | nil => simp at hw
    | cons b w =>
      have e : w.length = n := by simpa using hw
      have m := mem_words w
      rw [e] at m
      exact List.all_eq_true.mp (h a b) w m

def noForbiddenRim (w : Word) : Prop :=
  ∀ s r : Nat, s < w.length → 0 < r → r < w.length →
    forbidden (rimLength w s r) = false

def noForbiddenCentral (w : Word) : Prop :=
  ∀ m : Nat, m < 2^w.length → forbidden (centralLength w m) = false

theorem rimBad_iff (w : Word) : rimBad w = false ↔ noForbiddenRim w := by
  constructor
  · intro h s r hs hr hlt
    have ns : s ∈ List.range w.length := List.mem_range.mpr hs
    have z := List.any_eq_false.mp h s ns
    have f : ((List.range (w.length-1)).any
      fun c => forbidden (rimLength w s (c+1))) = false := Bool.eq_false_of_not_eq_true z
    have nu : r-1 ∈ List.range (w.length-1) := List.mem_range.mpr (by omega)
    have g := List.any_eq_false.mp f (r-1) nu
    rw [show r-1+1 = r by omega] at g
    exact Bool.eq_false_of_not_eq_true g
  · intro h
    apply List.any_eq_false.mpr
    intro s hs
    rw [Bool.not_eq_true]
    apply List.any_eq_false.mpr
    intro r hr
    rw [Bool.not_eq_true]
    apply h s (r+1) (List.mem_range.mp hs) (by omega)
    have hh := List.mem_range.mp hr
    omega

theorem centralBad_iff (w : Word) : centralBad w = false ↔ noForbiddenCentral w := by
  simp only [centralBad, noForbiddenCentral, List.any_eq_false, List.mem_range,
    Bool.not_eq_true]

end EGWheel
