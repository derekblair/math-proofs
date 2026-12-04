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
