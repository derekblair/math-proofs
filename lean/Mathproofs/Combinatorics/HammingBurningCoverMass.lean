import Lean

/-! Generic exact decomposition for finite ternary cover certificates.
These lemmas do not assert the finite H(12,3) arithmetic premises. -/
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

namespace TernaryCover

universe u v

inductive Digit where
  | a | b | c
  deriving DecidableEq, Repr

def bit (b : Bool) : Nat := if b then 1 else 0

def count {α : Type u} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => bit (p x) + count p xs

theorem count_append {α : Type u} (p : α → Bool) (xs ys : List α) :
    count p (xs ++ ys) = count p xs + count p ys := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih => simp [count, ih, Nat.add_assoc]

theorem count_map {α : Type u} {β : Type v} (p : β → Bool)
    (f : α → β) (xs : List α) :
    count p (xs.map f) = count (fun x => p (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [count, ih]

theorem count_false {α : Type u} (xs : List α) :
    count (fun _ => false) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [count, bit, ih]

theorem count_mono {α : Type u} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    count p xs ≤ count q xs := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
      have ht : count p xs ≤ count q xs :=
        ih (fun y hy => h y (by simp [hy]))
      have hh : bit (p x) ≤ bit (q x) := by
        cases hp : p x
        · simp [bit, hp]
        · have hq : q x = true := h x (by simp) hp
          simp [bit, hp, hq]
      exact Nat.add_le_add hh ht

theorem count_or_le {α : Type u} (p q : α → Bool) (xs : List α) :
    count (fun x => p x || q x) xs ≤ count p xs + count q xs := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
      have h : bit (p x || q x) ≤ bit (p x) + bit (q x) := by
        cases hp : p x <;> cases hq : q x <;> simp [bit, hp, hq]
      simp only [count]
      omega

def over {α : Type u} (bs : List (α → Bool)) (x : α) : Bool :=
  bs.any (fun b => b x)

def capacities {α : Type u} (xs : List α) (bs : List (α → Bool)) : Nat :=
  (bs.map (fun b => count b xs)).sum

theorem count_over_le {α : Type u} (xs : List α) (bs : List (α → Bool)) :
    count (over bs) xs ≤ capacities xs bs := by
  induction bs with
  | nil =>
      change count (fun _ : α => false) xs ≤ 0
      simp [count_false]
  | cons b bs ih =>
      have hs := count_or_le b (over bs) xs
      have hsteps :
          count (fun x => b x || over bs x) xs ≤
          count b xs + capacities xs bs :=
        Nat.le_trans hs (Nat.add_le_add_left ih _)
      change count (fun x => b x || over bs x) xs ≤ count b xs + capacities xs bs
      exact hsteps

def outside {α : Type u} (bs : List (α → Bool)) (x : α) : Bool :=
  !(over bs x)

/-- A prefix leaves more points than the entire remaining capacity. -/
theorem prefix_obstruction {α : Type u} (xs : List α)
    (pre tail : List (α → Bool))
    (h : capacities xs tail < count (outside pre) xs) :
    ¬ ∀ x ∈ xs, (over pre x || over tail x) = true := by
  intro all
  have hmon : count (outside pre) xs ≤ count (over tail) xs := by
    apply count_mono
    intro x hx ho
    have hall := all x hx
    cases hp : over pre x with
    | false => simpa [hp] using hall
    | true => simp [outside, hp] at ho
  have hle := Nat.le_trans hmon (count_over_le xs tail)
  omega

/-- The final logical split for a 9-round cover. The prefix contains the
radius 8,7,6 balls; fourth has radius 5; tail contains radii 4..0.
The radius-specific counting is supplied by the two capacity premises. -/
theorem nine_from_prefix_alternative {α : Type u} (xs : List α)
    (pre tail : List (α → Bool)) (fourth : α → Bool)
    (h4cap : count fourth xs ≤ 35313)
    (htcap : capacities xs tail ≤ 12333)
    (hsplit : 47646 < count (outside pre) xs ∨
      12333 < count (outside (pre ++ [fourth])) xs) :
    ¬ ∀ x ∈ xs, over (pre ++ (fourth :: tail)) x = true := by
  intro hall
  rcases hsplit with h3 | h4
  · have hc : capacities xs (fourth :: tail) < count (outside pre) xs := by
      simp only [capacities, List.map_cons, List.sum_cons] at htcap ⊢
      omega
    exact prefix_obstruction xs pre (fourth :: tail) hc (by
      intro x hx
      simpa [over, List.any_append] using hall x hx)
  · have hc : capacities xs tail < count (outside (pre ++ [fourth])) xs :=
      Nat.lt_of_le_of_lt htcap h4
    exact prefix_obstruction xs (pre ++ [fourth]) tail hc (by
      intro x hx
      simpa [over, List.any_append, Bool.or_assoc] using hall x hx)

def words : Nat → List (List Digit)
  | 0 => [[]]
  | n+1 =>
    (words n).map (Digit.a :: ·) ++
      (words n).map (Digit.b :: ·) ++
      (words n).map (Digit.c :: ·)

def sum3 (f : Digit → Nat) : Nat := f .a + f .b + f .c

/-- Coordinate-independent cube counting by separating the three choices
at the first coordinate. No finite arrays or native computation involved. -/
theorem count_words_succ (n : Nat) (p : List Digit → Bool) :
    count p (words (n+1)) =
      sum3 (fun d => count (fun w => p (d :: w)) (words n)) := by
  simp [words, count_append, count_map, sum3, Nat.add_assoc]

abbrev Vec (m : Nat) := Fin m → Nat

def plus {m : Nat} (a b : Vec m) : Vec m := fun i => a i + b i

theorem plus_swap {m : Nat} (x a b : Vec m) :
    plus (plus x a) b = plus (plus x b) a := by
  funext i
  simp [plus, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Generic coefficient counter: feed one ternary choice per column,
carry a finite list of additive counters, and test them at the end. -/
def mass {α : Type u} {m : Nat}
    (step : α → Digit → Vec m) (accept : Vec m → Bool) :
    List α → Vec m → Nat
  | [], v => bit (accept v)
  | c::cs, v => sum3 (fun d => mass step accept cs (plus v (step c d)))

/-- The recurrence is invariant under a coordinate permutation. -/
theorem mass_perm {α : Type u} {m : Nat}
    (step : α → Digit → Vec m) (accept : Vec m → Bool)
    {cs ds : List α} (h : List.Perm cs ds) :
    ∀ v, mass step accept cs v = mass step accept ds v := by
  induction h with
  | nil => intro v; rfl
  | cons c _ ih => intro v; simp [mass, sum3, ih]
  | swap c d t =>
      intro v
      simp only [mass, sum3]
      simp [plus_swap, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  | trans _ _ ih₁ ih₂ => intro v; exact (ih₁ v).trans (ih₂ v)

/-- Evaluate the same counter directly on an explicit word. -/
def run {α : Type u} {m : Nat} (step : α → Digit → Vec m)
    (v : Vec m) : List α → List Digit → Vec m
  | c::cs, d::ds => run step (plus v (step c d)) cs ds
  | _, _ => v

/-- Semantics of the finite recurrence: it really counts words with
accepted counters. The explicit-word side is *not* meant to compute
the 12-dimensional certificate. -/
theorem mass_eq_word_count {α : Type u} {m : Nat}
    (step : α → Digit → Vec m) (accept : Vec m → Bool) (cols : List α) :
    ∀ v, mass step accept cols v =
      count (fun w => accept (run step v cols w)) (words cols.length) := by
  induction cols with
  | nil => intro v; simp [mass, words, count, run]
  | cons c cs ih =>
      intro v
      simp [mass, count_words_succ, run, ih]

abbrev Triple := Digit × Digit × Digit

inductive TripleKind where
  | aaa | aab | aba | abb | abc
  deriving DecidableEq, Repr

def tripleKind (x : Triple) : TripleKind :=
  if x.1 = x.2.1 then (if x.1 = x.2.2 then .aaa else .aab)
  else if x.1 = x.2.2 then .aba
  else if x.2.1 = x.2.2 then .abb else .abc

def representative : TripleKind → Triple
  | .aaa => (.a,.a,.a)
  | .aab => (.a,.a,.b)
  | .aba => (.a,.b,.a)
  | .abb => (.a,.b,.b)
  | .abc => (.a,.b,.c)

def bump3 (x : Triple) (d : Digit) : Vec 3 :=
  Fin.cases (bit (decide (d = x.1)))
    (Fin.cases (bit (decide (d = x.2.1))) (fun _ => bit (decide (d = x.2.2))))

/-- A local symbol relabeling changes only the order of the three
possible updates. This finite check is independent of the accumulator. -/
theorem normalize_column (x : Triple) (f : Vec 3 → Nat) :
    sum3 (fun d => f (bump3 x d)) =
    sum3 (fun d => f (bump3 (representative (tripleKind x)) d)) := by
  obtain ⟨a,b,c⟩ := x
  cases a <;> cases b <;> cases c <;>
    simp [sum3, tripleKind, representative] <;>
    unfold bump3 <;> simp [bit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem normalize_triple_columns (accept : Vec 3 → Bool)
    (cols : List Triple) :
    ∀ v, mass bump3 accept cols v =
      mass (fun k => bump3 (representative k)) accept (cols.map tripleKind) v := by
  induction cols with
  | nil => intro v; rfl
  | cons c cs ih =>
      intro v
      simp only [mass, List.map_cons]
      have hc : ∀ d : Digit, mass bump3 accept cs (plus v (bump3 c d)) =
          mass (fun k => bump3 (representative k)) accept (cs.map tripleKind)
            (plus v (bump3 c d)) :=
        fun d => ih _
      calc
        _ = sum3 (fun d =>
            mass (fun k => bump3 (representative k)) accept (cs.map tripleKind)
              (plus v (bump3 c d))) := by simp only [sum3, hc]
        _ = _ := normalize_column c (fun w =>
            mass (fun k => bump3 (representative k)) accept (cs.map tripleKind) (plus v w))

def frequency (d : Digit) : List Digit → Nat
  | [] => 0
  | x::xs => bit (decide (d = x)) + frequency d xs

def hamming : List Digit → List Digit → Nat
  | x::xs, y::ys => bit (decide (x ≠ y)) + hamming xs ys
  | _, _ => 0

/-- The three multiplicities partition the word. -/
theorem frequencies_sum (w : List Digit) :
    frequency .a w + frequency .b w + frequency .c w = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      cases x <;> simp [frequency, bit] <;> omega

theorem constant_hamming_plus_frequency (d : Digit) (w : List Digit) :
    hamming (List.replicate w.length d) w + frequency d w = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      rw [List.length_cons, List.replicate_succ, hamming, frequency]
      by_cases h : d = x
      · subst x
        simp [bit]
        omega
      · simp [bit, h]
        omega

/-- Elementary ten-round upper certificate: the radius 9,8,7 balls
around the three constants already cover all length-12 ternary words. -/
theorem ten_cover_by_three_constants (w : List Digit) (h : w.length = 12) :
    hamming (List.replicate 12 .a) w ≤ 9 ∨
    hamming (List.replicate 12 .b) w ≤ 8 ∨
    hamming (List.replicate 12 .c) w ≤ 7 := by
  have ht := frequencies_sum w
  have ha := constant_hamming_plus_frequency .a w
  have hb := constant_hamming_plus_frequency .b w
  have hc := constant_hamming_plus_frequency .c w
  rw [h] at ht ha hb hc
  omega

#print axioms prefix_obstruction
#print axioms nine_from_prefix_alternative
#print axioms mass_perm
#print axioms mass_eq_word_count
#print axioms normalize_triple_columns
#print axioms ten_cover_by_three_constants

end TernaryCover

namespace TernaryCover

/-! Generic finite-bank semantic bridge. The hypotheses expose exactly the
local scatter identity needed for a list/array implementation. -/
theorem mass_zero_of_unsafe {α : Type u} {m : Nat}
    (step : α → Digit → Vec m) (accept : Vec m → Bool)
    (safe : Vec m → Prop)
    (accept_safe : ∀ v, accept v = true → safe v)
    (step_safe_back : ∀ c d v, safe (plus v (step c d)) → safe v) :
    ∀ cols v, ¬safe v → mass step accept cols v = 0 := by
  intro cols
  induction cols with
  | nil =>
      intro v hv
      change bit (accept v) = 0
      cases ha : accept v with
      | false => rfl
      | true => exact False.elim (hv (accept_safe v ha))
  | cons c cs ih =>
      intro v hv
      have hz (d : Digit) :
          mass step accept cs (plus v (step c d)) = 0 :=
        ih _ (fun hs => hv (step_safe_back c d v hs))
      simp [mass, sum3, hz]

/-- Any one-column exact scatter on weighted banks produces the same
answer as the backwards mass recurrence, even when it drops dead states.
The local scatter identity is only required for functions vanishing
on unsafe states. -/
theorem certified_fold_of_scatter {α : Type u} {Bank : Type v} {m : Nat}
    (step : α → Digit → Vec m) (accept : Vec m → Bool)
    (safe : Vec m → Prop)
    (accept_safe : ∀ v, accept v = true → safe v)
    (step_safe_back : ∀ c d v, safe (plus v (step c d)) → safe v)
    (tally : Bank → (Vec m → Nat) → Nat)
    (advance : Bank → α → Bank)
    (scatter : ∀ bank c f, (∀ v, ¬safe v → f v = 0) →
      tally (advance bank c) f =
        tally bank (fun v => sum3 (fun d => f (plus v (step c d))))) :
    ∀ cols bank, tally (cols.foldl advance bank) (fun v => bit (accept v)) =
      tally bank (mass step accept cols) := by
  intro cols
  induction cols with
  | nil => intro bank; rfl
  | cons c cs ih =>
      intro bank
      simp only [List.foldl_cons]
      rw [ih, scatter]
      · rfl
      · exact mass_zero_of_unsafe step accept safe accept_safe step_safe_back cs

def sparseTally {m : Nat} (f : Vec m → Nat) : List (Vec m × Nat) → Nat
  | [] => 0
  | (v,w)::rows => w * f v + sparseTally f rows

def sparseAdvance {α : Type u} {m : Nat} (step : α → Digit → Vec m)
    (c : α) : List (Vec m × Nat) → List (Vec m × Nat)
  | [] => []
  | (v,w)::rows =>
      (plus v (step c .a),w)::(plus v (step c .b),w)::
        (plus v (step c .c),w)::sparseAdvance step c rows

theorem sparse_scatter {α : Type u} {m : Nat} (step : α → Digit → Vec m)
    (c : α) (f : Vec m → Nat) (rows : List (Vec m × Nat)) :
    sparseTally f (sparseAdvance step c rows) =
      sparseTally (fun v => sum3 (fun d => f (plus v (step c d)))) rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      rcases row with ⟨v,w⟩
      simp [sparseTally, sparseAdvance, sum3, Nat.mul_add, Nat.add_assoc, ih]

/-- A simple exact forward evaluator with no compression. It gives a
reference for proving sparse or array compression independently. -/
theorem sparse_fold_correct {α : Type u} {m : Nat}
    (step : α → Digit → Vec m) (accept : Vec m → Bool)
    (cols : List α) (v : Vec m) :
    sparseTally (fun s => bit (accept s))
      (cols.foldl (fun rows c => sparseAdvance step c rows) [(v,1)]) =
      mass step accept cols v := by
  have h := certified_fold_of_scatter step accept
    (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun rows f => sparseTally f rows) (fun rows c => sparseAdvance step c rows)
    (fun rows c f _ => sparse_scatter step c f rows) cols [(v,1)]
  simpa [sparseTally] using h

#print axioms mass_zero_of_unsafe
#print axioms certified_fold_of_scatter
#print axioms sparse_scatter
#print axioms sparse_fold_correct

end TernaryCover


namespace TernaryCover

/-- For every ternary word of length at least two, the three constants
cover with the first three radii of Tokushige's proposed burning number.
This is the elementary upper bound, not the conjectured lower bound. -/
theorem three_constants_upper (w : List Digit) (h : 2 ≤ w.length) :
    let n := w.length
    let b := (2*n)/3 + 2
    hamming (List.replicate n .a) w ≤ b - 1 ∨
    hamming (List.replicate n .b) w ≤ b - 2 ∨
    hamming (List.replicate n .c) w ≤ b - 3 := by
  dsimp
  have ht := frequencies_sum w
  have ha := constant_hamming_plus_frequency .a w
  have hb := constant_hamming_plus_frequency .b w
  have hc := constant_hamming_plus_frequency .c w
  omega

end TernaryCover

#print axioms TernaryCover.three_constants_upper

namespace TernaryCover

abbrev TripleMultiplicity := Nat × Nat × Nat × Nat × Nat

def kindMultiplicity (xs : List TripleKind) : TripleMultiplicity :=
  (xs.count .aaa, xs.count .aab, xs.count .aba, xs.count .abb, xs.count .abc)

def groupedKinds : TripleMultiplicity → List TripleKind
  | (a,b,c,d,e) => List.replicate a .aaa ++ List.replicate b .aab ++
      List.replicate c .aba ++ List.replicate d .abb ++ List.replicate e .abc

theorem kinds_perm_grouped (xs : List TripleKind) :
    xs.Perm (groupedKinds (kindMultiplicity xs)) := by
  apply List.perm_iff_count.mpr
  intro x
  cases x <;> simp [groupedKinds, kindMultiplicity, List.count_append, List.count_replicate]

theorem kind_multiplicity_length (xs : List TripleKind) :
    let (a,b,c,d,e) := kindMultiplicity xs
    a+b+c+d+e = xs.length := by
  have h := (kinds_perm_grouped xs).length_eq.symm
  simpa [groupedKinds, kindMultiplicity, Nat.add_assoc] using h

/-- All column orders with the same five triple-type multiplicities
have the same exact uncovered mass, before any numeric evaluation. -/
theorem triple_mass_eq_grouped
    (accept : Vec 3 → Bool) (cols : List Triple) (v : Vec 3) :
    mass bump3 accept cols v =
      mass (fun k => bump3 (representative k)) accept
        (groupedKinds (kindMultiplicity (cols.map tripleKind))) v := by
  rw [normalize_triple_columns]
  exact mass_perm _ _ (kinds_perm_grouped (cols.map tripleKind)) v

end TernaryCover

#print axioms TernaryCover.triple_mass_eq_grouped

namespace TernaryCover

abbrev QuadColumn := Triple × Digit

def normalizedFourth (x : Triple) (d : Digit) : Digit :=
  if d = x.1 then .a
  else if x.1 = x.2.1 ∧ x.1 = x.2.2 then .b
  else if d = (if x.1 = x.2.1 then x.2.2 else x.2.1) then .b
  else .c

def quadKind (c : QuadColumn) : TripleKind × Digit :=
  (tripleKind c.1, normalizedFourth c.1 c.2)

def quadRepresentative (k : TripleKind × Digit) : QuadColumn :=
  (representative k.1, k.2)

def bump4 (c : QuadColumn) (d : Digit) : Vec 4 :=
  Fin.cases (bit (decide (d = c.1.1)))
    (Fin.cases (bit (decide (d = c.1.2.1)))
      (Fin.cases (bit (decide (d = c.1.2.2)))
        (fun _ => bit (decide (d = c.2)))))

set_option maxHeartbeats 4000000 in
theorem normalize_quad_column (c : QuadColumn) (f : Vec 4 → Nat) :
    sum3 (fun d => f (bump4 c d)) =
    sum3 (fun d => f (bump4 (quadRepresentative (quadKind c)) d)) := by
  obtain ⟨⟨a,b,c⟩,w⟩ := c
  cases a <;> cases b <;> cases c <;> cases w <;>
    simp [sum3, quadRepresentative, quadKind, normalizedFourth, tripleKind, representative] <;>
    unfold bump4 <;> simp [bit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem normalize_quad_columns (accept : Vec 4 → Bool)
    (cols : List QuadColumn) :
    ∀ v, mass bump4 accept cols v =
      mass (fun k => bump4 (quadRepresentative k)) accept (cols.map quadKind) v := by
  induction cols with
  | nil => intro v; rfl
  | cons c cs ih =>
      intro v
      simp only [mass, List.map_cons]
      have hc : ∀ d : Digit, mass bump4 accept cs (plus v (bump4 c d)) =
          mass (fun k => bump4 (quadRepresentative k)) accept (cs.map quadKind)
            (plus v (bump4 c d)) := fun d => ih _
      calc
        _ = sum3 (fun d =>
            mass (fun k => bump4 (quadRepresentative k)) accept
              (cs.map quadKind) (plus v (bump4 c d))) := by simp only [sum3, hc]
        _ = _ := normalize_quad_column c (fun w =>
          mass (fun k => bump4 (quadRepresentative k)) accept (cs.map quadKind) (plus v w))

end TernaryCover

#print axioms TernaryCover.normalize_quad_columns



namespace HammingCover
universe u

/-- Sum a function over 0,...,n-1. Recursion is arranged for exact
kernel renormalization on small fixed bounds. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem sumTo_congr (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumTo, sumTo, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_zero (n : Nat) : sumTo (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumTo, ih]

theorem sumTo_add (f g : Nat → Nat) (n : Nat) :
    sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumTo, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Fubini for finite rectangular sums. -/
theorem sumTo_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sumTo (fun i => sumTo (f i) n) m =
      sumTo (fun j => sumTo (fun i => f i j) m) n := by
  induction m with
  | zero => simp [sumTo, sumTo_zero]
  | succ m ih =>
      rw [sumTo, ih]
      have h : (fun j => sumTo (fun i => f i j) (m+1)) =
          (fun j => sumTo (fun i => f i j) m + f m j) := rfl
      rw [h, sumTo_add]

/-- Taking a bounded prefix by a predicate agrees with truncating the
summation range. -/
theorem sumTo_prefix (f : Nat → Nat) (n b : Nat) :
    sumTo (fun i => if i < b then f i else 0) n =
      sumTo f (min n b) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
      rw [sumTo, ih]
      by_cases h : n < b
      · have ha : min n b = n := by omega
        have hb : min (n+1) b = n+1 := by omega
        rw [if_pos h, ha, hb, sumTo]
      · have ha : min n b = b := by omega
        have hb : min (n+1) b = b := by omega
        rw [if_neg h, Nat.add_zero, ha, hb]

/-- Destination-to-source translation for a nonnegative coordinate
increment. The destination condition prevents truncated subtraction
from erroneously treating a missing predecessor as state zero. -/
theorem sumTo_shift_pull (f : Nat → Nat → Nat) (inc n : Nat) :
    sumTo (fun t => if inc ≤ t then f (t-inc) t else 0) n =
      sumTo (fun s => f s (s+inc)) (n-inc) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
      rw [sumTo, ih]
      by_cases h : inc ≤ n
      · have hs : n+1-inc = n-inc+1 := by omega
        have ht : n-inc+inc=n := by omega
        rw [if_pos h, hs, sumTo, ht]
      · have hs : n+1-inc = n-inc := by omega
        rw [if_neg h, Nat.add_zero, hs]

/-- Exact gather/source identity. Each output t gathers f(t-inc,t),
whereas each predecessor s scatters precisely to s+inc if in bounds. -/
theorem sumTo_gather_eq_scatter (f : Nat → Nat → Nat) (inc n : Nat) :
    sumTo (fun t => if inc ≤ t then f (t-inc) t else 0) n =
      sumTo (fun s => if s+inc<n then f s (s+inc) else 0) n := by
  rw [sumTo_shift_pull]
  have h : (fun s : Nat => if s+inc<n then f s (s+inc) else 0) =
      (fun s : Nat => if s<n-inc then f s (s+inc) else 0) := by
    funext s
    have ht : s+inc<n ↔ s<n-inc := by omega
    simp [ht]
  rw [h, sumTo_prefix]
  have hn : min n (n-inc) = n-inc := by omega
  rw [hn]

#print axioms sumTo_swap
#print axioms sumTo_gather_eq_scatter

end HammingCover

namespace HammingCover

def boxSum (f : List Nat → Nat) : List Nat → Nat
  | [] => f []
  | n::ns => sumTo (fun i => boxSum (fun xs => f (i::xs)) ns) n

theorem boxSum_zero (bounds : List Nat) : boxSum (fun _ => 0) bounds = 0 := by
  induction bounds with
  | nil => rfl
  | cons n ns ih =>
      rw [boxSum]
      simp [ih, sumTo_zero]

/-- Gather from the translated predecessor of a given destination.
An underflowing digit contributes zero rather than an index-zero
predecessor via natural subtraction. -/
def pull :
    List Nat → (List Nat → List Nat → Nat) → List Nat → Nat
  | [], f, [] => f [] []
  | d::ds, f, t::ts =>
      if d ≤ t then pull ds (fun y z => f ((t-d)::y) (t::z)) ts else 0
  | _, _, _ => 0

/-- Scatter to the translated destination of a given source.
An overflowing digit contributes zero. -/
def push :
    List Nat → List Nat → (List Nat → List Nat → Nat) → List Nat → Nat
  | [], [], f, [] => f [] []
  | n::ns, d::ds, f, s::ss =>
      if s+d<n then push ns ds (fun y z => f (s::y) ((s+d)::z)) ss else 0
  | _, _, _, _ => 0

/-- Multi-index destination/predecessor reindexing for every rectangular
bank. It proves the local tally identity for each single-digit update
once the implementation is written in gather form. -/
theorem box_gather_eq_scatter (bounds deltas : List Nat)
    (h : bounds.length = deltas.length) (f : List Nat → List Nat → Nat) :
    boxSum (pull deltas f) bounds = boxSum (push bounds deltas f) bounds := by
  induction bounds generalizing deltas f with
  | nil =>
      cases deltas with
      | nil => rfl
      | cons d ds => simp at h
  | cons n ns ih =>
      cases deltas with
      | nil => simp at h
      | cons d ds =>
          have htail : ns.length = ds.length := by
            simp only [List.length_cons] at h
            omega
          change sumTo (fun t => boxSum (fun ts => pull (d::ds) f (t::ts)) ns) n =
            sumTo (fun s => boxSum (fun ss => push (n::ns) (d::ds) f (s::ss)) ns) n
          calc
            _ = sumTo (fun t => if d ≤ t then
                    boxSum (pull ds (fun y z => f ((t-d)::y) (t::z))) ns
                  else 0) n := by
                    apply sumTo_congr
                    intro t ht
                    by_cases he : d ≤ t
                    · simp [pull,he]
                    · simp [pull,he,boxSum_zero]
            _ = sumTo (fun s => if s+d<n then
                    boxSum (pull ds (fun y z => f (s::y) ((s+d)::z))) ns
                  else 0) n :=
                    sumTo_gather_eq_scatter
                      (fun s t => boxSum (pull ds (fun y z => f (s::y) (t::z))) ns) d n
            _ = _ := by
                    apply sumTo_congr
                    intro s hs
                    by_cases he : s+d<n
                    · simp only [push, if_pos he]
                      exact ih ds htail _
                    · simp [push,he,boxSum_zero]

#print axioms box_gather_eq_scatter
end HammingCover

namespace HammingCover

def addDigits : List Nat → List Nat → List Nat
  | a::as, b::bs => (a+b)::addDigits as bs
  | _, _ => []

def fits : List Nat → List Nat → Bool
  | [], [] => true
  | n::ns, s::ss => decide (s<n) && fits ns ss
  | _, _ => false

theorem boxSum_length_congr (f g : List Nat → Nat) (caps : List Nat)
    (h : ∀ v, v.length = caps.length → f v = g v) :
    boxSum f caps = boxSum g caps := by
  induction caps generalizing f g with
  | nil =>
      exact h [] rfl
  | cons n ns ih =>
      simp only [boxSum]
      apply sumTo_congr
      intro i hi
      apply ih
      intro xs hxs
      exact h (i::xs) (by simp [hxs])

theorem pull_mul (d t : List Nat) (h : d.length = t.length)
    (p q : List Nat → Nat) :
    pull d (fun s _ => p s) t * q t =
      pull d (fun s v => p s * q v) t := by
  induction d generalizing t p q with
  | nil =>
      cases t with
      | nil => rfl
      | cons t ts => simp at h
  | cons u us ih =>
      cases t with
      | nil => simp at h
      | cons v vs =>
          have htail : us.length = vs.length := by
            simp only [List.length_cons] at h
            omega
          by_cases ht : u ≤ v
          · simp only [pull, if_pos ht]
            exact ih vs htail (fun s => p ((v-u)::s)) (fun t => q (v::t))
          · simp [pull, ht]

theorem push_eval (caps d s : List Nat) (hc : caps.length = d.length)
    (hs : s.length = d.length) (p q : List Nat → Nat) :
    push caps d (fun u v => p u * q v) s =
      if fits caps (addDigits s d) then p s * q (addDigits s d) else 0 := by
  induction caps generalizing d s p q with
  | nil =>
      cases d with
      | nil =>
          cases s with
          | nil => rfl
          | cons s ss => simp at hs
      | cons d ds => simp at hc
  | cons n ns ih =>
      cases d with
      | nil => simp at hc
      | cons a as =>
          cases s with
          | nil => simp at hs
          | cons x xs =>
              have ht1 : ns.length = as.length := by
                simp only [List.length_cons] at hc
                omega
              have ht2 : xs.length = as.length := by
                simp only [List.length_cons] at hs
                omega
              by_cases ht : x+a<n
              · simp [push, addDigits, fits, ht]
                exact ih as xs ht1 ht2 (fun u => p (x::u)) (fun v => q ((x+a)::v))
              · simp [push, addDigits, fits, ht]

/-- Complete semantic tally identity for one gathered digit update.
Iterating it with the three symbol choices gives the local Hamming
transition. It is independent of any Array or integer representation
of the bank. -/
theorem gather_weighted_step (caps d : List Nat) (hc : caps.length = d.length)
    (p q : List Nat → Nat)
    (qsafe : ∀ v, fits caps v = false → q v = 0) :
    boxSum (fun t => pull d (fun s _ => p s) t * q t) caps =
      boxSum (fun s => p s * q (addDigits s d)) caps := by
  calc
    _ = boxSum (pull d (fun s t => p s * q t)) caps := by
      apply boxSum_length_congr
      intro t ht
      exact pull_mul d t (hc.symm.trans ht.symm) p q
    _ = boxSum (push caps d (fun s t => p s * q t)) caps :=
      box_gather_eq_scatter caps d hc _
    _ = _ := by
      apply boxSum_length_congr
      intro s hs
      rw [push_eval caps d s hc (hs.trans hc) p q]
      cases hf : fits caps (addDigits s d) with
      | true => simp [hf]
      | false => simp [hf, qsafe _ hf]

#print axioms gather_weighted_step

end HammingCover

namespace HammingCover
universe u

def bankSize : List Nat → Nat
  | [] => 1
  | n::ns => n * bankSize ns

def rank : List Nat → List Nat → Nat
  | _::ns, x::xs => rank ns xs + bankSize ns * x
  | _, _ => 0

def unrank : List Nat → Nat → List Nat
  | [], _ => []
  | _::ns, i => (i / bankSize ns) :: unrank ns (i % bankSize ns)

theorem rank_lt_size (caps s : List Nat) (h : fits caps s = true) :
    rank caps s < bankSize caps := by
  induction caps generalizing s with
  | nil => simp [rank, bankSize]
  | cons n ns ih =>
      cases s with
      | nil => simp [fits] at h
      | cons x xs =>
          have ht : x<n ∧ fits ns xs = true := by simpa [fits] using h
          have hl := ih xs ht.2
          have hb : bankSize ns * (x+1) ≤ bankSize ns * n :=
            Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_add, Nat.mul_one] at hb
          simp only [rank, bankSize]
          rw [Nat.mul_comm n (bankSize ns)]
          omega

theorem unrank_rank (caps s : List Nat) (h : fits caps s = true) :
    unrank caps (rank caps s) = s := by
  induction caps generalizing s with
  | nil =>
      cases s with
      | nil => rfl
      | cons x xs => simp [fits] at h
  | cons n ns ih =>
      cases s with
      | nil => simp [fits] at h
      | cons x xs =>
          have ht : x<n ∧ fits ns xs = true := by simpa [fits] using h
          have hl := rank_lt_size ns xs ht.2
          have hpos : 0 < bankSize ns := by omega
          simp [unrank, rank, Nat.add_mul_div_left _ _ hpos,
            Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, ih xs ht.2]

theorem boxSum_fit_congr (caps : List Nat) (f g : List Nat → Nat)
    (h : ∀ s, fits caps s = true → f s = g s) :
    boxSum f caps = boxSum g caps := by
  induction caps generalizing f g with
  | nil => exact h [] rfl
  | cons n ns ih =>
      simp only [boxSum]
      apply sumTo_congr
      intro i hi
      apply ih
      intro xs hx
      exact h (i::xs) (by simp [fits, hi, hx])

theorem boxSum_add (caps : List Nat) (f g : List Nat → Nat) :
    boxSum (fun s => f s + g s) caps = boxSum f caps + boxSum g caps := by
  induction caps generalizing f g with
  | nil => rfl
  | cons n ns ih =>
      simp only [boxSum, ih, sumTo_add]

abbrev Dense (caps : List Nat) := Vector Nat (bankSize caps)

def readDense (caps : List Nat) (p : Dense caps) (s : List Nat) : Nat :=
  if h : rank caps s < bankSize caps then p[rank caps s] else 0

def denseOf (caps : List Nat) (f : List Nat → Nat) : Dense caps :=
  Vector.ofFn (fun i => f (unrank caps i.val))

theorem readDense_of (caps s : List Nat) (f : List Nat → Nat)
    (h : fits caps s = true) :
    readDense caps (denseOf caps f) s = f s := by
  have hl := rank_lt_size caps s h
  simp [readDense, denseOf, hl, Vector.getElem_ofFn, unrank_rank caps s h]

def sumList (f : List Nat → Nat) : List (List Nat) → Nat
  | [] => 0
  | d::ds => f d + sumList f ds

def denseGather (caps : List Nat) (p : Dense caps) (moves : List (List Nat)) :
    Dense caps :=
  denseOf caps (fun t =>
    sumList (fun d => pull d (fun s _ => readDense caps p s) t) moves)

def denseTally (caps : List Nat) (p : Dense caps) (q : List Nat → Nat) :
    Nat := boxSum (fun s => readDense caps p s * q s) caps

theorem gather_steps (caps : List Nat) (moves : List (List Nat))
    (hm : ∀ d ∈ moves, d.length = caps.length)
    (p q : List Nat → Nat) (hq : ∀ s, fits caps s = false → q s = 0) :
    boxSum (fun t => sumList (fun d => pull d (fun s _ => p s) t) moves * q t) caps =
      boxSum (fun s => p s * sumList (fun d => q (addDigits s d)) moves) caps := by
  induction moves with
  | nil => simp [sumList, boxSum_zero]
  | cons d ds ih =>
      have hd : caps.length = d.length := (hm d (by simp)).symm
      have ht : ∀ m ∈ ds, m.length = caps.length := by
        intro m hh
        exact hm m (by simp [hh])
      simp only [sumList, Nat.add_mul, Nat.mul_add, boxSum_add]
      rw [gather_weighted_step caps d hd p q hq, ih ht]

theorem dense_scatter (caps : List Nat) (moves : List (List Nat))
    (hm : ∀ d ∈ moves, d.length = caps.length)
    (p : Dense caps) (q : List Nat → Nat)
    (hq : ∀ s, fits caps s = false → q s = 0) :
    denseTally caps (denseGather caps p moves) q =
      denseTally caps p (fun s => sumList (fun d => q (addDigits s d)) moves) := by
  unfold denseTally denseGather
  calc
    _ = boxSum (fun t =>
        sumList (fun d => pull d (fun s _ => readDense caps p s) t) moves * q t) caps := by
      apply boxSum_fit_congr
      intro s hs
      rw [readDense_of _ _ _ hs]
    _ = _ := gather_steps caps moves hm (readDense caps p) q hq

#print axioms rank_lt_size
#print axioms unrank_rank
#print axioms dense_scatter

end HammingCover

namespace HammingCover

def clippedMass (caps : List Nat) (accept : List Nat → Nat) :
    List (List (List Nat)) → List Nat → Nat
  | [], s => if fits caps s then accept s else 0
  | c::cs, s =>
      if fits caps s then
        sumList (fun d => clippedMass caps accept cs (addDigits s d)) c
      else 0

theorem clipped_off (caps : List Nat) (accept : List Nat → Nat)
    (cs : List (List (List Nat))) (s : List Nat) (h : fits caps s = false) :
    clippedMass caps accept cs s = 0 := by
  cases cs <;> simp [clippedMass, h]

theorem dense_fold (caps : List Nat) (accept : List Nat → Nat)
    (cs : List (List (List Nat)))
    (h : ∀ c ∈ cs, ∀ d ∈ c, d.length = caps.length) (p : Dense caps) :
    denseTally caps (cs.foldl (denseGather caps) p) accept =
      denseTally caps p (clippedMass caps accept cs) := by
  induction cs generalizing p with
  | nil =>
      unfold denseTally
      simp only [List.foldl_nil]
      apply boxSum_fit_congr
      intro s hs
      simp [clippedMass, hs]
  | cons c cs ih =>
      have hc : ∀ d ∈ c, d.length = caps.length := h c (by simp)
      have ht : ∀ c ∈ cs, ∀ d ∈ c, d.length = caps.length := by
        intro c hm
        exact h c (by simp [hm])
      simp only [List.foldl_cons]
      rw [ih ht, dense_scatter caps c hc p
        (clippedMass caps accept cs) (clipped_off caps accept cs)]
      unfold denseTally
      apply boxSum_fit_congr
      intro s hs
      simp [clippedMass, hs]

def zeros (caps : List Nat) : List Nat := List.replicate caps.length 0

theorem sumTo_only_zero (f : Nat → Nat) (n : Nat) (h : 0 < n) :
    sumTo (fun i => if i=0 then f i else 0) n = f 0 := by
  have he : (fun i : Nat => if i=0 then f i else 0) =
      (fun i : Nat => if i<1 then f i else 0) := by
    funext i
    have hi : i<1 ↔ i=0 := by omega
    simp [hi]
  rw [he, sumTo_prefix]
  have hn : min n 1 = 1 := by omega
  rw [hn]
  simp [sumTo]

theorem boxSum_only_zeros (caps : List Nat) (q : List Nat → Nat)
    (h : fits caps (zeros caps) = true) :
    boxSum (fun s => if s=zeros caps then q s else 0) caps = q (zeros caps) := by
  induction caps generalizing q with
  | nil => simp [boxSum, zeros]
  | cons n ns ih =>
      have hzz : zeros (n::ns) = 0::zeros ns := by simp [zeros, List.replicate_succ]
      have hp : 0<n ∧ fits ns (zeros ns)=true := by simpa [hzz, fits] using h
      rw [hzz, boxSum]
      calc
        _ = sumTo (fun i => if i=0 then
              boxSum (fun xs => if xs=zeros ns then q (0::xs) else 0) ns
            else 0) n := by
          apply sumTo_congr
          intro i hi
          by_cases hh : i=0
          · subst i
            simp
          · simp [hh, boxSum_zero]
        _ = _ := by rw [sumTo_only_zero _ _ hp.1, ih (fun xs => q (0::xs)) hp.2]

def denseInitial (caps : List Nat) : Dense caps :=
  denseOf caps (fun s => if s=zeros caps then 1 else 0)

theorem dense_initial_tally (caps : List Nat) (q : List Nat → Nat)
    (h : fits caps (zeros caps) = true) :
    denseTally caps (denseInitial caps) q = q (zeros caps) := by
  unfold denseTally denseInitial
  calc
    _ = boxSum (fun s => if s=zeros caps then q s else 0) caps := by
      apply boxSum_fit_congr
      intro s hs
      rw [readDense_of _ _ _ hs]
      by_cases hg : s=zeros caps <;> simp [hg]
    _ = _ := boxSum_only_zeros caps q h

/-- Exact whole-fold equivalence for the dense vector evaluator. -/
theorem dense_evaluate (caps : List Nat) (accept : List Nat → Nat)
    (cs : List (List (List Nat)))
    (h : ∀ c ∈ cs, ∀ d ∈ c, d.length = caps.length)
    (h0 : fits caps (zeros caps) = true) :
    denseTally caps (cs.foldl (denseGather caps) (denseInitial caps)) accept =
      clippedMass caps accept cs (zeros caps) := by
  rw [dense_fold caps accept cs h, dense_initial_tally _ _ h0]

#print axioms dense_evaluate

end HammingCover

namespace HammingCover
open TernaryCover
universe u

theorem fits_add_back (caps s d : List Nat)
    (hs : s.length = caps.length) (hd : d.length = caps.length)
    (h : fits caps (addDigits s d) = true) : fits caps s = true := by
  induction caps generalizing s d with
  | nil =>
      cases s with
      | nil => rfl
      | cons x xs => simp at hs
  | cons n ns ih =>
      cases s with
      | nil => simp at hs
      | cons x xs =>
          cases d with
          | nil => simp at hd
          | cons y ys =>
              have ha : x+y<n ∧ fits ns (addDigits xs ys) = true := by
                simpa [addDigits, fits] using h
              have hxs : xs.length = ns.length := by
                simpa using hs
              have hys : ys.length = ns.length := by
                simpa using hd
              have hxn : x<n := by omega
              simp [fits, hxn, ih xs ys hxs hys ha.2]

theorem addDigits_ofFn {m : Nat} (v d : TernaryCover.Vec m) :
    addDigits (List.ofFn v) (List.ofFn d) = List.ofFn (TernaryCover.plus v d) := by
  induction m with
  | zero => rfl
  | succ n ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
      simp only [addDigits, TernaryCover.plus, List.cons.injEq, true_and]
      exact ih (fun i => v i.succ) (fun i => d i.succ)

def threeMoves {α : Type u} {m : Nat}
    (step : α → TernaryCover.Digit → TernaryCover.Vec m) (c : α) :
    List (List Nat) :=
  [List.ofFn (step c .a), List.ofFn (step c .b), List.ofFn (step c .c)]

theorem threeMoves_lengths {α : Type u} {m : Nat}
    (step : α → TernaryCover.Digit → TernaryCover.Vec m)
    (cs : List α) (caps : List Nat) (hlen : caps.length = m) :
    ∀ c ∈ cs.map (threeMoves step), ∀ d ∈ c, d.length = caps.length := by
  intro c hc d hd
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hc
  subst c
  simp only [threeMoves, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h <;> simp [h, hlen]

/-- The list-based implementation and the literal-word recurrence agree,
including zero pruning. The only semantic hypothesis is that accepted
states fit the caps. -/
theorem clippedMatchesMass {α : Type u} {m : Nat}
    (step : α → TernaryCover.Digit → TernaryCover.Vec m)
    (accept : TernaryCover.Vec m → Bool) (caps : List Nat) (hlen : caps.length = m)
    (safe : ∀ v, accept v = true → fits caps (List.ofFn v) = true)
    (acceptL : List Nat → Nat)
    (ha : ∀ v, fits caps (List.ofFn v) = true →
      acceptL (List.ofFn v) = TernaryCover.bit (accept v)) :
    ∀ cs v, clippedMass caps acceptL (cs.map (threeMoves step)) (List.ofFn v) =
      TernaryCover.mass step accept cs v := by
  intro cs v
  have hn (d : TernaryCover.Vec m) : (List.ofFn d).length = caps.length :=
    by simp [hlen]
  have back (c : α) (d : TernaryCover.Digit) (s : TernaryCover.Vec m)
      (hh : fits caps (List.ofFn (TernaryCover.plus s (step c d))) = true) :
      fits caps (List.ofFn s) = true := by
    rw [← addDigits_ofFn] at hh
    exact fits_add_back caps (List.ofFn s) (List.ofFn (step c d)) (hn s) (hn _) hh
  have hz (as : List α) (s : TernaryCover.Vec m)
      (hh : fits caps (List.ofFn s) = false) : TernaryCover.mass step accept as s = 0 :=
    TernaryCover.mass_zero_of_unsafe step accept
      (fun t => fits caps (List.ofFn t) = true) safe back as s (by simp [hh])
  induction cs generalizing v with
  | nil =>
      cases hf : fits caps (List.ofFn v) with
      | false => simp [clippedMass, hf, hz [] v hf]
      | true => simpa [clippedMass, hf, mass] using ha v hf
  | cons c cs ih =>
      cases hf : fits caps (List.ofFn v) with
      | false => simp [clippedMass, hf, hz (c::cs) v hf]
      | true =>
          simp [clippedMass, hf, threeMoves, sumList, addDigits_ofFn, ih,
            TernaryCover.mass, TernaryCover.sum3, Nat.add_assoc]

theorem ofFn_zero_state {m : Nat} (caps : List Nat) (h : caps.length = m) :
    List.ofFn (fun _ : Fin m => (0 : Nat)) = zeros caps := by
  unfold zeros
  rw [h]
  clear h caps
  induction m with
  | zero => rfl
  | succ n ih =>
      rw [List.ofFn_succ, List.replicate_succ]
      simp [ih]

/-- Dense gather from the actual zero bank equals semantic word counting. -/
theorem denseMassCorrect {α : Type u} {m : Nat}
    (step : α → TernaryCover.Digit → TernaryCover.Vec m)
    (accept : TernaryCover.Vec m → Bool) (caps : List Nat) (hlen : caps.length = m)
    (safe : ∀ v, accept v = true → fits caps (List.ofFn v) = true)
    (acceptL : List Nat → Nat)
    (ha : ∀ v, fits caps (List.ofFn v) = true →
      acceptL (List.ofFn v) = TernaryCover.bit (accept v))
    (h0 : fits caps (zeros caps) = true) (cs : List α) :
    denseTally caps ((cs.map (threeMoves step)).foldl (denseGather caps)
        (denseInitial caps)) acceptL =
      TernaryCover.mass step accept cs (fun _ => 0) := by
  rw [dense_evaluate caps acceptL _ (threeMoves_lengths step cs caps hlen) h0,
    ← ofFn_zero_state caps hlen]
  exact clippedMatchesMass step accept caps hlen safe acceptL ha cs _

#print axioms denseMassCorrect

end HammingCover

namespace HammingCover
open TernaryCover
universe u

def denseCount {α : Type u} {m : Nat}
    (step : α → TernaryCover.Digit → TernaryCover.Vec m)
    (caps : List Nat) (cs : List α) : Nat :=
  denseTally caps
    ((cs.map (threeMoves step)).foldl (denseGather caps) (denseInitial caps))
    (fun _ => 1)

/-- Dense dynamic program counts the literal ternary words whose
final match counters fall in the rectangular box. -/
theorem denseCount_counts_words {α : Type u} {m : Nat}
    (step : α → TernaryCover.Digit → TernaryCover.Vec m)
    (caps : List Nat) (hlen : caps.length = m)
    (h0 : fits caps (zeros caps) = true) (cs : List α) :
    denseCount step caps cs =
      TernaryCover.count
        (fun w => fits caps (List.ofFn (TernaryCover.run step (fun _ => 0) cs w)))
        (TernaryCover.words cs.length) := by
  unfold denseCount
  rw [denseMassCorrect step (fun v => fits caps (List.ofFn v)) caps hlen
    (fun _ h => h) (fun _ => 1) (by intros v h; simp [TernaryCover.bit, h]) h0]
  exact TernaryCover.mass_eq_word_count _ _ _ _

def bumpFour (c : TernaryCover.Triple × TernaryCover.Digit)
    (d : TernaryCover.Digit) : TernaryCover.Vec 4 :=
  Fin.cases (TernaryCover.bit (decide (d = c.1.1)))
    (Fin.cases (TernaryCover.bit (decide (d = c.1.2.1)))
      (Fin.cases (TernaryCover.bit (decide (d = c.1.2.2)))
        (fun _ => TernaryCover.bit (decide (d = c.2)))))

def denseOutsideThree (cs : List TernaryCover.Triple) : Nat :=
  denseCount TernaryCover.bump3 [4,5,6] cs

def denseOutsideFour (cs : List (TernaryCover.Triple × TernaryCover.Digit)) : Nat :=
  denseCount bumpFour [4,5,6,7] cs

theorem denseOutsideThree_counts (cs : List TernaryCover.Triple) :
    denseOutsideThree cs =
      TernaryCover.count
        (fun w => fits [4,5,6]
          (List.ofFn (TernaryCover.run TernaryCover.bump3 (fun _ => 0) cs w)))
        (TernaryCover.words cs.length) :=
  denseCount_counts_words _ _ rfl rfl cs

theorem denseOutsideFour_counts (cs : List (TernaryCover.Triple × TernaryCover.Digit)) :
    denseOutsideFour cs =
      TernaryCover.count
        (fun w => fits [4,5,6,7]
          (List.ofFn (TernaryCover.run bumpFour (fun _ => 0) cs w)))
        (TernaryCover.words cs.length) :=
  denseCount_counts_words _ _ rfl rfl cs

#print axioms denseCount_counts_words
#print axioms denseOutsideThree_counts
#print axioms denseOutsideFour_counts

end HammingCover


#eval HammingCover.denseOutsideThree (List.replicate 12 (.a,.b,.c))
#eval HammingCover.denseOutsideFour (List.replicate 12 ((.a,.b,.c),.a))

