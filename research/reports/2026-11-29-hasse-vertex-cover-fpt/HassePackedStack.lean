import HasseWordFlow

/-! Store a positive run by its bit and the number of repetitions
*after* the first. A pop never traverses padding. Word construction
stops as soon as the remaining magnitude vanishes. -/
namespace HasseCounting.Stack.Packed

abbrev Tape := List (Bool × ℕ)

def expand : Tape → List Bool
  | [] => []
  | (b,n) :: xs => List.replicate (n+1) b ++ expand xs

def block (b : Bool) : ℕ → Tape
  | 0 => []
  | n+1 => [(b,n)]

def plain (xs : List Bool) : Tape := xs.map (fun b => (b,0))

def pop : Tape → Option Bool × Tape
  | [] => (none, [])
  | (b,0) :: xs => (some b, xs)
  | (b,n+1) :: xs => (some b, (b,n) :: xs)

theorem expand_append (xs ys : Tape) :
    expand (xs ++ ys) = expand xs ++ expand ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,n⟩ := x
    simp only [List.cons_append, expand, ih, List.append_assoc]

theorem expand_block (b : Bool) (n : ℕ) : expand (block b n) = List.replicate n b := by
  cases n <;> simp [block, expand]

theorem expand_plain (xs : List Bool) : expand (plain xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (b :: ·) ih

theorem pop_spec (xs : Tape) :
    (pop xs).1 = (expand xs).head? ∧ expand (pop xs).2 = (expand xs).tail := by
  cases xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs =>
    obtain ⟨b, n⟩ := x
    cases n <;> simp [pop, expand, List.replicate_succ]

def word : ℕ → ℕ → Tape
  | 0, _ => []
  | w+1, n =>
    if n = 0 then block false (w+1)
    else (n % 2 == 1, 0) :: word w (n / 2)

private theorem expand_bits (w n : ℕ) : expand (word w n) = bits w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    by_cases h : n = 0
    · subst n
      rw [word, ite_eq_left rfl, expand_block, Arith.bits_zero]
    · rw [word, ite_eq_right h, bits]
      exact congrArg ((n % 2 == 1) :: ·) (ih (n / 2))

/-- This includes truncation, even for a zero-width word. -/
theorem expand_word (w n : ℕ) : expand (word w n) = enc w n := by
  rw [expand_bits]
  apply enc_of_mod (bits_length w n)
  rw [value_bits]
  exact_mod_cast Nat.mod_mod n (2^w)

end HasseCounting.Stack.Packed
