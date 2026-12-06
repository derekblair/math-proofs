prelude
import Init.Data.List.Count
import Init.Data.Nat.Lemmas
import Init.Omega

namespace ExactTwoRows

def singles (a : Bool) : List Bool → Nat
  | [] => 0
  | x::xs => singles a xs + if x = a then 1 else 0

def countPairs (a b : Bool) : List Bool → Nat
  | [] => 0
  | x::xs => countPairs a b xs + if x = a then singles b xs else 0

def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + n

/-- All ways to retain exactly two distinct positions in chronological order.
The sublist headed by `x` selects its first position there and its second later. -/
def allOrderedPairs : List Bool → List (Bool × Bool)
  | [] => []
  | x::xs => xs.map (fun b => (x,b)) ++ allOrderedPairs xs

theorem singles_as_countP (a : Bool) (s : List Bool) :
    singles a s = s.countP (fun b => decide (b = a)) := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = a <;> simp [singles, ih, h, Nat.add_comm]

theorem pair_count_correct (a b : Bool) (s : List Bool) :
    countPairs a b s = (allOrderedPairs s).countP (fun x => decide (x = (a,b))) := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = a
    · subst x
      simp [countPairs, allOrderedPairs, ih, List.countP_append, List.countP_map,
        Function.comp_def, singles_as_countP, Nat.add_comm]
    · simp [countPairs, allOrderedPairs, ih, List.countP_append, List.countP_map,
        Function.comp_def, h]

theorem count_all (s : List Bool) : (allOrderedPairs s).length = triangle s.length := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [allOrderedPairs, triangle, ih, Nat.add_comm]

theorem count_ones_zeros (s : List Bool) : singles false s + singles true s = s.length := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [singles] <;> omega

theorem diagonal (a : Bool) (s : List Bool) :
    countPairs a a s = triangle (singles a s) := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = a <;> simp [countPairs, singles, ih, h, triangle]

theorem total_cross (s : List Bool) :
    countPairs false true s + countPairs true false s =
      singles false s * singles true s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [countPairs, singles, Nat.add_mul, Nat.mul_add] <;> omega

theorem count_append (b : Bool) (s t : List Bool) :
    singles b (s ++ t) = singles b s + singles b t := by
  induction s with
  | nil => simp [singles]
  | cons x xs ih =>
    by_cases h : x = b <;> simp [singles, h, ih] <;> omega

theorem pair_append (a b : Bool) (s t : List Bool) :
    countPairs a b (s++t) =
      countPairs a b s + countPairs a b t + singles a s * singles b t := by
  induction s with
  | nil => simp [singles, countPairs]
  | cons x xs ih =>
    by_cases h : x=a <;>
      simp [countPairs, singles, h, ih, count_append, Nat.add_mul] <;> omega

theorem singles_replicate (a b : Bool) (n : Nat) :
    singles a (List.replicate n b) = if b = a then n else 0 := by
  induction n with
  | zero => by_cases h : b=a <;> simp [singles, h]
  | succ n ih =>
    rw [List.replicate_succ, singles, ih]
    by_cases h : b = a <;> simp [h]

theorem pair_replicate (a b c : Bool) (n : Nat) :
    countPairs a b (List.replicate n c) = if c=a ∧ c=b then triangle n else 0 := by
  induction n with
  | zero => by_cases h : c=a ∧ c=b <;> simp [countPairs, triangle, h]
  | succ n ih =>
    rw [List.replicate_succ, countPairs, ih, singles_replicate]
    cases a <;> cases b <;> cases c <;> simp [triangle]

def sortedWord (z o : Nat) := List.replicate z false ++ List.replicate o true

theorem sorted_certificate (z o : Nat) :
    singles false (sortedWord z o) = z ∧ singles true (sortedWord z o) = o ∧
    countPairs false true (sortedWord z o) = z*o ∧ countPairs true false (sortedWord z o) = 0 := by
  simp [sortedWord, count_append, singles_replicate, pair_append, pair_replicate]

theorem triangle_square (n : Nat) : 2 * triangle n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triangle, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

theorem triangle_choose_two (n : Nat) : triangle n = n*(n-1)/2 := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := triangle_square (n+1)
    simp only [Nat.add_sub_cancel] at *
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at h
    rw [Nat.add_mul, Nat.one_mul]
    omega

#print axioms triangle_choose_two
#print axioms pair_count_correct
#print axioms count_all
#print axioms diagonal
#print axioms total_cross
#print axioms sorted_certificate

end ExactTwoRows
