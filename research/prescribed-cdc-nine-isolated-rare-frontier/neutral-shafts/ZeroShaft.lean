import Std
namespace NineSignature
set_option maxRecDepth 16384
set_option maxHeartbeats 0

abbrev Mat := List Nat
abbrev State := Mat × Nat

def c : List Nat := [1,2,3]
def values : List Nat := [0,1,2,3]
def loc (a b : Nat) : Nat := (a - 1) * 3 + (b - 1)
def cell (M : Mat) (a b : Nat) : Nat := M[loc a b]!
def pow (b : Bool) : Nat := if b then 1 else 0

def zero : State := ([1,0,0,0,1,0,0,0,1],0)

def choices (mask : Nat) : List Nat := values.filter fun i => Nat.testBit mask i

def step (S : State) (rare : Bool) : State :=
  ((c.flatMap fun a => c.map fun b =>
    (values.filter fun q =>
      c.any fun v => (v != b) &&
        (Nat.testBit (cell S.1 a v) (q ^^^ (if rare then v ^^^ b else 0))))
    |>.foldl (fun x q => x + 2^q) 0), min (S.2 + pow rare) 2)

def states : List State := [
  ([1, 0, 0, 0, 1, 0, 0, 0, 1],0),
  ([0, 1, 1, 1, 0, 1, 1, 1, 0],0),
  ([0, 8, 4, 8, 0, 2, 4, 2, 0],1),
  ([1, 1, 1, 1, 1, 1, 1, 1, 1],0),
  ([12, 2, 2, 4, 10, 4, 8, 8, 6],1),
  ([12, 4, 8, 2, 10, 8, 2, 4, 6],1),
  ([1, 8, 4, 8, 1, 2, 4, 2, 1],2),
  ([12, 10, 6, 12, 10, 6, 12, 10, 6],1),
  ([2, 14, 14, 14, 4, 14, 14, 14, 8],1),
  ([12, 3, 3, 5, 10, 5, 9, 9, 6],2),
  ([12, 12, 12, 10, 10, 10, 6, 6, 6],1),
  ([2, 7, 11, 7, 4, 13, 11, 13, 8],2),
  ([12, 5, 9, 3, 10, 9, 3, 5, 6],2),
  ([14, 14, 14, 14, 14, 14, 14, 14, 14],1),
  ([13, 11, 7, 13, 11, 7, 13, 11, 7],2),
  ([15, 13, 13, 11, 15, 11, 7, 7, 15],2),
  ([3, 15, 15, 15, 5, 15, 15, 15, 9],2),
  ([15, 11, 7, 13, 15, 7, 13, 11, 15],2),
  ([14, 7, 11, 7, 14, 13, 11, 13, 14],2),
  ([13, 13, 13, 11, 11, 11, 7, 7, 7],2),
  ([15, 15, 15, 15, 15, 15, 15, 15, 15],2),
  ([13, 15, 15, 15, 11, 15, 15, 15, 7],2)
]

theorem steps_mem :
    states.all (fun s => states.contains (step s false) && states.contains (step s true)) = true := by decide

theorem zero_in : zero ∈ states := by decide

theorem first_in : ∀ (xs : List Bool) (s : State), s ∈ states → xs.foldl step s ∈ states := by
  intro xs
  induction xs with
  | nil => intro s h; exact h
  | cons x xs ih =>
    intro s h
    change xs.foldl step (step s x) ∈ states
    apply ih
    have h' := List.all_eq_true.mp steps_mem s h
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h'
    cases x
    · exact List.contains_iff_mem.mp h₀
    · exact List.contains_iff_mem.mp h₁

def hasZero (s : State) : Bool := s.1.any fun m => Nat.testBit m 0

theorem zero_certificate :
    states.all (fun s => hasZero s == (s.2 != 1)) = true := by decide

theorem zero_except_single (xs : List Bool) :
    hasZero (xs.foldl step zero) = ((xs.foldl step zero).2 != 1) := by
  have h := List.all_eq_true.mp zero_certificate _ (first_in xs zero zero_in)
  exact beq_iff_eq.mp h

theorem clipped_count (w : List Bool) (s : State) (hs : s.2 ≤ 2) :
    (w.foldl step s).2 = min (s.2 + (w.filter id).length) 2 := by
  induction w generalizing s with
  | nil => simp [Nat.min_eq_left hs]

  | cons x w ih =>
    change (w.foldl step (step s x)).2 = _
    rw [ih _ (by unfold step; omega)]
    cases x <;> simp [step, pow] <;> omega

theorem zero_exactly_unless_one (w : List Bool) :
    hasZero (w.foldl step zero) = ((w.filter id).length != 1) := by
  rw [zero_except_single, clipped_count _ _ (by decide)]
  have h : zero.2 = 0 := rfl
  rw [h, Nat.zero_add]
  by_cases z : (w.filter id).length = 1
  · simp [z]
  · have Q : min (w.filter id).length 2 ≠ 1 := by omega
    show (!(min (w.filter id).length 2 == 1)) = (!((w.filter id).length == 1))
    rw [beq_eq_false_iff_ne.mpr z, beq_eq_false_iff_ne.mpr Q]

def M (w : List Bool) : Mat := (w.foldl step zero).1
def p := M [true]
def E (m : Mat) (a b : Nat) : List Nat := choices (cell m a b)
def test (F G H : Mat) (x y z w : Nat) : Bool :=
  c.any fun a => c.any fun b => (a != y) && (b != z) &&
    (E F x a).any fun u => (E G (a ^^^ y) (b ^^^ z)).any fun v =>
     (E H b w).any fun t => u ^^^ v ^^^ t == 0

def patterns (F G H : Mat) : List Bool :=
  [test F G H 1 1 2 2, test F G H 1 2 1 2, test F G H 1 2 2 1]

example : patterns p p p = [true,true,false] := by decide
example : patterns p (M []) p = [true,false,true] := by decide
example : patterns p (M [false]) p = [false,false,false] := by decide
example : patterns p (M [false,false]) p = [true,false,true] := by decide

def pairPure : Bool :=
  (E p 1 3).any fun a => (E p 1 3).contains a

def starPure : Bool :=
  (E p 1 2).any fun a => (E p 2 3).any fun b =>
    (E p 3 1).any fun c => a ^^^ b ^^^ c == 0

example : pairPure = true := by decide
example : starPure = true := by decide

#print axioms zero_except_single
end NineSignature
