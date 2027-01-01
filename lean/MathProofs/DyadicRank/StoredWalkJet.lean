import Init

/-! Integer value and marked tangent. The mark on a square-free
monomial keeps precisely the monomials containing the requested site. -/
namespace DyadicRank.StoredWalk

abbrev Jet := Int × Int

namespace Jet

def zero : Jet := (0, 0)
def one : Jet := (1, 0)
def plus (a b : Jet) : Jet := (a.1+b.1, a.2+b.2)
def times (a b : Jet) : Jet := (a.1*b.1, a.2*b.1 + b.2*a.1)
def op : Bool → Jet → Jet → Jet
  | false => plus
  | true => times

theorem times_assoc (a b c : Jet) : times (times a b) c = times a (times b c) := by
  simp only [times, Int.add_mul, Prod.mk.injEq]
  constructor <;> ac_rfl

theorem times_plus (a b c : Jet) : times a (plus b c) = plus (times a b) (times a c) := by
  simp [times, plus, Int.mul_add, Int.add_mul, Int.add_assoc, Int.add_left_comm]

theorem plus_times (a b c : Jet) : times (plus a b) c = plus (times a c) (times b c) := by
  simp [times, plus, Int.mul_add, Int.add_mul, Int.add_assoc, Int.add_left_comm]

variable {α β : Type}

def sum (f : α → Jet) : List α → Jet
  | [] => zero
  | a :: as => plus (f a) (sum f as)

def prod (f : α → Jet) : List α → Jet
  | [] => one
  | a :: as => times (f a) (prod f as)

theorem sum_append (f : α → Jet) (l r : List α) :
    sum f (l ++ r) = plus (sum f l) (sum f r) := by
  induction l with
  | nil => simp [sum, plus, zero]
  | cons a l ih => simp [sum, ih, plus, Int.add_assoc]

theorem prod_append (f : α → Jet) (l r : List α) :
    prod f (l ++ r) = times (prod f l) (prod f r) := by
  induction l with
  | nil => simp [prod, one, times]
  | cons a l ih => simp only [List.cons_append, prod, ih, times_assoc]

theorem sum_flat (f : α → Jet) (g : β → List α) (xs : List β) :
    sum f (xs.flatMap g) = sum (fun x => sum f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, sum_append, ih, sum]

theorem sum_times (f : α → Jet) (xs : List α) (v : Jet) :
    times (sum f xs) v = sum (fun a => times (f a) v) xs := by
  induction xs with
  | nil => simp [sum, zero, times]
  | cons x xs ih => rw [sum, plus_times, ih, sum]

theorem prepend (f : α → Jet) (a : List α) (xs : List (List α)) :
    times (prod f a) (sum (prod f) xs) = sum (prod f) (xs.map (a ++ ·)) := by
  induction xs with
  | nil => simp [sum, zero, times]
  | cons x xs ih => rw [sum, times_plus, ih, List.map_cons, sum, prod_append]

def mark [DecidableEq α] (w : α → Int) (i j : α) : Jet :=
  (w j, if j = i then w j else 0)

def weight (w : α → Int) (xs : List α) := (xs.map w).prod

theorem retain [DecidableEq α] (w : α → Int) (i : α) {xs : List α} (h : xs.Nodup) :
    prod (mark w i) xs = (weight w xs, if i ∈ xs then weight w xs else 0) := by
  induction xs with
  | nil => simp [prod, weight, one]
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    rw [prod, ih ht]
    by_cases he : x = i
    · subst x
      simp [weight, times, mark, hn]
    · by_cases hm : i ∈ xs <;> simp [weight, times, mark, he, Ne.symm he, hm, Int.mul_comm]

def pinned [DecidableEq α] (w : α → Int) (i : α) (xs : List (List α)) :=
  ((xs.filter (fun m => decide (i ∈ m))).map (weight w)).sum

theorem retain_sum [DecidableEq α] (w : α → Int) (i : α) (xs : List (List α))
    (h : ∀ m ∈ xs, m.Nodup) :
    (sum (prod (mark w i)) xs).2 = pinned w i xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sum, retain w i (h x List.mem_cons_self)]
    have ht := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    by_cases hm : i ∈ x <;> simp [plus, ht, pinned, hm]

end Jet
end DyadicRank.StoredWalk
