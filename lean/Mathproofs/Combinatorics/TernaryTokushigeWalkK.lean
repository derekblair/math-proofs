import Mathproofs.Combinatorics.TernaryTokushigeJointK
import Mathproofs.Combinatorics.TernaryTokushigeSplitBlocks
import Mathproofs.Combinatorics.TernaryTokushigeSymmetry

/-!
# Tokushige's problem: `k`-parametric partition-bypass walk and fast coalescing checker

This module provides the `k`-parametric profile-space reduction from `TokushigeProblem.Statement k`
to:

1. A balanced `KeyTree` of `ShapeCertified k` shapes, indexed by the exact base-16 multiset hash
   `shapeKey` (no runtime sorting or list equality in the inner loop);
2. A one-line partition-completeness check (`allPartsCovered (3 * k + 1) goodTree badShapes = true`)
   proving every partition of `3 * k + 1` into `≤ 9` positive parts lies in `goodTree` or
   `badShapes`, thereby discharging all ordinary profiles with zero profile walking;
3. A multiset-permutation bad-shape walker (`walkBadShapeOK`) enumerating only the distinct
   18-symmetry canonical-maximum (`CanonMax`) profiles of each bad shape, with a fast 1-pair-merge
   coalescing checker (`checkMerge2`) plus a general 9-block fallback (`checkCoalU`); and
4. Solvability of the small list `res` of split-block residual profiles (`TokushigeSplitBlocks`).

Main theorems:
* `exists_canonMax`: 18-symmetry reduction to a `CanonMax` centre sequence.
* `mem_enumParts_shapeOf`: every 9-type profile of total `N` has `shapeOf n ∈ enumParts 9 N 1`.
* `mem_vals_of_hasKey`: soundness of base-16 `shapeKey` BST lookup (`KeyTree.hasKey`).
* `checkMerge2_sound`, `checkCoalU_sound`: soundness of the fast and general coalescing checkers
  against `TokushigeBlocks.FirstBands k` and `goodTree.vals`.
* `badShapeCovered_of_ok`: soundness of `walkBadShapeOK`.
* `statement_of_walkK`: unconditional `TokushigeProblem.Statement k`.
-/

namespace TokushigeWalkK

open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct TokushigeBlocks
open TokushigeSymmetry TokushigeJointK TokushigeSplitBlocks OneCenterBudget Tokushige7

/-! ## Small kernel-reduction helpers -/

theorem brec_ble {α : Sort _} (x y : α) (a b : Nat) :
    Bool.rec x y (Nat.ble a b) = if a ≤ b then y else x := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, _root_.ite_eq_left h]
  · rw [Bool.eq_false_iff.mpr (fun e => h (Nat.ble_eq.mp e)), _root_.ite_eq_right h]

theorem brec_beq {α : Sort _} (x y : α) (a b : Nat) :
    Bool.rec x y (Nat.beq a b) = if a = b then y else x := by
  by_cases h : a = b
  · rw [Nat.beq_eq.mpr h, _root_.ite_eq_left h]
  · rw [Bool.eq_false_iff.mpr (fun e => h (Nat.beq_eq.mp e)), _root_.ite_eq_right h]

theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
theorem nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl

theorem sum9_profile (u0 u1 u2 : Word) (h0 : u0.length = N) (h1 : u1.length = N)
    (h2 : u2.length = N) : sum9 (profile u0 u1 u2) = N := by
  let v2 := differenceWord u0 u1
  let v3 := differenceWord u0 u2
  have hv2 : v2.length = N := by rw [differences_length u0 u1 (h0.trans h1.symm), h0]
  have hv3 : v3.length = N := by rw [differences_length u0 u2 (h0.trans h2.symm), h0]
  have hts : (typesOf v2 v3).length = N := by rw [typesOf_length v2 v3 (hv2.trans hv3.symm), hv2]
  have hcount : ∀ l : List (Fin 9), sum9 (fun t => l.count t) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have h1 : sum9 (fun t => (x :: xs).count t) =
          sum9 (fun t => xs.count t + (if x = t then 1 else 0)) := by
        apply sum9_congr; intro t
        rw [List.count_cons]
        by_cases hxt : x = t
        · subst hxt; simp
        · have hne : (x == t) = false := beq_false_of_ne hxt
          simp [hne, hxt]
      rw [h1, sum9_add, ih, sum9_single, List.length_cons]
  exact (hcount (typesOf v2 v3)).trans hts

/-! ## 9-tuples and lexicographic order -/

/-- The 9 entries of `n : Fin 9 → Nat` as a list. -/
def toList9 (n : Fin 9 → Nat) : List Nat :=
  [n 0, n 1, n 2, n 3, n 4, n 5, n 6, n 7, n 8]

/-- Lexicographic `≤` on lists of equal length (returns `true` if `a ≤_lex b`). -/
def lexLE : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      if x < y then true else if x = y then lexLE xs ys else false

theorem lexLE_refl : ∀ l : List Nat, lexLE l l = true
  | [] => rfl
  | x :: xs => by
    simp only [lexLE, Nat.lt_irrefl, ↓reduceIte, lexLE_refl xs]

theorem lexLE_total : ∀ a b : List Nat, lexLE a b = true ∨ lexLE b a = true
  | [], _ => Or.inl (by cases ‹List Nat› <;> rfl)
  | _ :: _, [] => Or.inr rfl
  | x :: xs, y :: ys => by
    unfold lexLE
    by_cases hlt : x < y
    · exact Or.inl (by simp [hlt])
    · by_cases heq : x = y
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact lexLE_total xs ys
      · have hgt : y < x := by omega
        exact Or.inr (by simp [hgt])

theorem lexLE_trans : ∀ {a b c : List Nat},
    lexLE a b = true → lexLE b c = true → lexLE a c = true
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, _ => rfl
  | [], _ :: _, _ :: _, _, _ => rfl
  | [], _ :: _, [], _, h2 => by cases h2
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    unfold lexLE at h1 h2 ⊢
    by_cases hxy : x < y
    · by_cases hyz : y < z
      · have hxz : x < z := Nat.lt_trans hxy hyz
        simp [hxz]
      · by_cases heyz : y = z
        · subst heyz; simp [hxy]
        · simp [hyz, heyz] at h2
    · by_cases hexy : x = y
      · subst hexy
        simp only [Nat.lt_irrefl, ↓reduceIte] at h1
        by_cases hyz : x < z
        · simp [hyz]
        · by_cases heyz : x = z
          · subst heyz
            simp only [Nat.lt_irrefl, ↓reduceIte] at h2 ⊢
            exact lexLE_trans h1 h2
          · simp [hyz, heyz] at h2
      · simp [hxy, hexy] at h1

theorem lexLE_head {x y : Nat} {xs ys : List Nat} (h : lexLE (x :: xs) (y :: ys) = true) :
    x ≤ y := by
  unfold lexLE at h
  by_cases hlt : x < y
  · omega
  · by_cases heq : x = y
    · omega
    · simp [hlt, heq] at h

/-- Fast 9-entry lexicographic `a ≤_lex b` with early exit on the first entry. -/
noncomputable def lex9F (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat) : Bool :=
  Bool.rec false
    (Bool.rec true
      (Bool.rec false (Bool.rec true
        (Bool.rec false (Bool.rec true
          (Bool.rec false (Bool.rec true
            (Bool.rec false (Bool.rec true
              (Bool.rec false (Bool.rec true
                (Bool.rec false (Bool.rec true
                  (Bool.rec false (Bool.rec true
                    (Nat.ble a8 b8)
                  (Nat.beq a7 b7)) (Nat.ble a7 b7))
                (Nat.beq a6 b6)) (Nat.ble a6 b6))
              (Nat.beq a5 b5)) (Nat.ble a5 b5))
            (Nat.beq a4 b4)) (Nat.ble a4 b4))
          (Nat.beq a3 b3)) (Nat.ble a3 b3))
        (Nat.beq a2 b2)) (Nat.ble a2 b2))
      (Nat.beq a1 b1)) (Nat.ble a1 b1))
    (Nat.beq a0 b0))
  (Nat.ble a0 b0)

theorem lex9F_eq (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat) :
    lex9F a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 =
      lexLE [a0, a1, a2, a3, a4, a5, a6, a7, a8] [b0, b1, b2, b3, b4, b5, b6, b7, b8] := by
  have step : ∀ (a b : Nat) (k : Bool) (xs ys : List Nat),
      k = lexLE xs ys →
      (Bool.rec false (Bool.rec true k (Nat.beq a b)) (Nat.ble a b) : Bool) =
        lexLE (a :: xs) (b :: ys) := by
    intro a b k xs ys hk
    rw [brec_ble, brec_beq, hk]
    show (if a ≤ b then if a = b then lexLE xs ys else true else false) =
      if a < b then true else if a = b then lexLE xs ys else false
    by_cases hlt : a < b
    · have hle : a ≤ b := by omega
      have hne : a ≠ b := by omega
      simp [hlt, hle, hne]
    · by_cases heq : a = b
      · subst heq; simp
      · have hnle : ¬ a ≤ b := by omega
        simp [hlt, heq, hnle]
  unfold lex9F
  rw [step a0 b0 _ _ _ (step a1 b1 _ _ _ (step a2 b2 _ _ _ (step a3 b3 _ _ _
    (step a4 b4 _ _ _ (step a5 b5 _ _ _ (step a6 b6 _ _ _ (step a7 b7 _ _ _ ?_)))))))]
  show Nat.ble a8 b8 = if a8 < b8 then true else if a8 = b8 then true else false
  by_cases hlt : a8 < b8
  · simp [hlt, Nat.ble_eq.mpr (by omega : a8 ≤ b8)]
  · by_cases heq : a8 = b8
    · subst heq; simp [Nat.ble_eq.mpr (Nat.le_refl a8)]
    · have hnle : ¬ a8 ≤ b8 := by omega
      simp [hlt, heq, Bool.eq_false_iff.mpr (fun e => hnle (Nat.ble_eq.mp e))]

/-! ## 18-symmetry canonical maximum (`CanonMax`) -/

/-- The type permutation induced by translating `u₁` by `d₁`, `u₂` by `d₂`, and optionally
negating all centres (`neg = true`). -/
def orbAct (d₁ d₂ : Digit) (neg : Bool) (t : Fin 9) : Fin 9 :=
  transType (negDigit d₁) (negDigit d₂) (if neg then negType t else t)

/-- All 18 elements `(d₁, d₂, neg)` of the symmetry group of the first three centres. -/
def orb18 : List (Digit × Digit × Bool) :=
  [(.a, .a, false), (.a, .a, true),
   (.a, .b, false), (.a, .b, true),
   (.a, .c, false), (.a, .c, true),
   (.b, .a, false), (.b, .a, true),
   (.b, .b, false), (.b, .b, true),
   (.b, .c, false), (.b, .c, true),
   (.c, .a, false), (.c, .a, true),
   (.c, .b, false), (.c, .b, true),
   (.c, .c, false), (.c, .c, true)]

/-- Group multiplication on `orb18` matching `orbAct g1 (orbAct g2 t)`. -/
def orbMul (g1 g2 : Digit × Digit × Bool) : Digit × Digit × Bool :=
  let (a1, b1, s1) := g1
  let (a2, b2, s2) := g2
  let a2' := if s1 then negDigit a2 else a2
  let b2' := if s1 then negDigit b2 else b2
  (addDigit a1 a2', addDigit b1 b2', xor s1 s2)

theorem orbMul_mem (g1 g2 : Digit × Digit × Bool) : orbMul g1 g2 ∈ orb18 := by
  rcases g1 with ⟨a1, b1, s1⟩; rcases g2 with ⟨a2, b2, s2⟩
  cases a1 <;> cases b1 <;> cases s1 <;> cases a2 <;> cases b2 <;> cases s2 <;> decide

theorem orbAct_mul (g1 g2 : Digit × Digit × Bool) (t : Fin 9) :
    orbAct g1.1 g1.2.1 g1.2.2 (orbAct g2.1 g2.2.1 g2.2.2 t) =
      orbAct (orbMul g1 g2).1 (orbMul g1 g2).2.1 (orbMul g1 g2).2.2 t := by
  rcases g1 with ⟨a1, b1, s1⟩; rcases g2 with ⟨a2, b2, s2⟩
  revert t
  cases a1 <;> cases b1 <;> cases s1 <;> cases a2 <;> cases b2 <;> cases s2 <;> decide

theorem orbAct_id (t : Fin 9) : orbAct .a .a false t = t := by revert t; decide

/-- A profile `n` is a **canonical maximum** if it is lexicographically maximal in its
18-element symmetry orbit. -/
def CanonMax (n : Fin 9 → Nat) : Prop :=
  ∀ g ∈ orb18, lexLE (toList9 fun t => n (orbAct g.1 g.2.1 g.2.2 t)) (toList9 n) = true

theorem exists_lexMax {α : Type} (f : α → List Nat) :
    ∀ (a : α) (l : List α), ∃ x ∈ a :: l, ∀ y ∈ a :: l, lexLE (f y) (f x) = true
  | a, [] => ⟨a, List.mem_cons_self, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact lexLE_refl _
      · cases hy⟩
  | a, b :: l => by
    obtain ⟨x, hx, hmax⟩ := exists_lexMax f b l
    rcases lexLE_total (f a) (f x) with h | h
    · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact hmax y hy
    · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact lexLE_refl _
      · exact lexLE_trans (hmax y hy) h

/-- Applying symmetry `g = (d₁, d₂, neg)` to a centre sequence `u`. -/
def actCentres {k : Nat} (g : Digit × Digit × Bool)
    (u : Fin (3 * k + 1) → Word) : Fin (3 * k + 1) → Word :=
  let c : Fin (3 * k + 1) → Digit := fun j =>
    if j.val = 1 then g.1 else if j.val = 2 then g.2.1 else .a
  let u1 := shiftAll c u
  if g.2.2 then negAll u1 else u1

theorem actCentres_length {k : Nat} (g : Digit × Digit × Bool)
    (u : Fin (3 * k + 1) → Word) (hu : ∀ j, (u j).length = 3 * k + 1) (j : Fin (3 * k + 1)) :
    (actCentres g u j).length = 3 * k + 1 := by
  unfold actCentres
  cases g.2.2
  · simp [shiftAll, shiftWord_length, hu j]
  · simp [negAll, shiftAll, negWord_length, shiftWord_length, hu j]

theorem solvable_of_actCentres {k : Nat} (g : Digit × Digit × Bool)
    (u : Fin (3 * k + 1) → Word) (hu : ∀ j, (u j).length = 3 * k + 1)
    (h : Solvable k (actCentres g u)) : Solvable k u := by
  unfold actCentres at h
  cases hg : g.2.2
  · rw [hg] at h; simp only [Bool.false_eq_true, ite_false] at h
    exact solvable_of_shiftAll k _ u hu h
  · rw [hg] at h; simp only [ite_true] at h
    have hu1 : ∀ j, (shiftAll (fun j => if j.val = 1 then g.1 else if j.val = 2 then g.2.1 else .a) u j).length = 3 * k + 1 :=
      fun j => by simp [shiftAll, shiftWord_length, hu j]
    exact solvable_of_shiftAll k _ u hu (solvable_of_negAll k _ hu1 h)

theorem shiftWord_a (w : Word) : shiftWord .a w = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    show addDigit x .a :: shiftWord .a xs = x :: xs
    rw [ih]; cases x <;> rfl

theorem profile_actCentres {k : Nat} (hk : 2 ≤ k) (g : Digit × Digit × Bool)
    (u : Fin (3 * k + 1) → Word) (t : Fin 9) :
    profile (actCentres g u ⟨0, by omega⟩) (actCentres g u ⟨1, by omega⟩)
        (actCentres g u ⟨2, by omega⟩) t =
      profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) (orbAct g.1 g.2.1 g.2.2 t) := by
  unfold actCentres orbAct
  cases hg : g.2.2
  · simp only [Bool.false_eq_true, ite_false, shiftAll, show (0 : Nat) ≠ 1 by decide,
      show (0 : Nat) ≠ 2 by decide, show (2 : Nat) ≠ 1 by decide, shiftWord_a]
    exact profile_shift g.1 g.2.1 _ _ _ t
  · simp only [ite_true, negAll, shiftAll, show (0 : Nat) ≠ 1 by decide,
      show (0 : Nat) ≠ 2 by decide, show (2 : Nat) ≠ 1 by decide, ite_false, shiftWord_a]
    rw [profile_neg, profile_shift]

/-- **Every centre sequence reduces by 18-symmetry to one whose profile is `CanonMax`.** -/
theorem exists_canonMax {k : Nat} (hk : 2 ≤ k) (u : Fin (3 * k + 1) → Word)
    (hu : ∀ j, (u j).length = 3 * k + 1) :
    ∃ u' : Fin (3 * k + 1) → Word,
      (∀ j, (u' j).length = 3 * k + 1) ∧
      CanonMax (profile (u' ⟨0, by omega⟩) (u' ⟨1, by omega⟩) (u' ⟨2, by omega⟩)) ∧
      (Solvable k u' → Solvable k u) := by
  let p := profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)
  let f : Digit × Digit × Bool → List Nat := fun g =>
    toList9 fun t => p (orbAct g.1 g.2.1 g.2.2 t)
  obtain ⟨gBest, _, hmax⟩ := exists_lexMax f (.a, .a, false) orb18.tail
  refine ⟨actCentres gBest u, actCentres_length gBest u hu, ?_, solvable_of_actCentres gBest u hu⟩
  intro g _
  have hprof : ∀ t, profile (actCentres gBest u ⟨0, by omega⟩)
      (actCentres gBest u ⟨1, by omega⟩) (actCentres gBest u ⟨2, by omega⟩) t =
      p (orbAct gBest.1 gBest.2.1 gBest.2.2 t) :=
    fun t => profile_actCentres hk gBest u t
  have hL : toList9 (fun t => profile (actCentres gBest u ⟨0, by omega⟩)
      (actCentres gBest u ⟨1, by omega⟩) (actCentres gBest u ⟨2, by omega⟩) (orbAct g.1 g.2.1 g.2.2 t)) =
      f (orbMul gBest g) := by
    simp only [toList9, f, hprof, orbAct_mul]
  have hR : toList9 (profile (actCentres gBest u ⟨0, by omega⟩)
      (actCentres gBest u ⟨1, by omega⟩) (actCentres gBest u ⟨2, by omega⟩)) = f gBest := by
    simp only [toList9, f, hprof]
  rw [hL, hR]
  exact hmax (orbMul gBest g) (orbMul_mem gBest g)

/-- Fast kernel predicate checking all 17 nontrivial elements of `orb18` against `(n0..n8)`.
Early-exits on the first coordinate `n_t < n0` via `lex9F`. -/
noncomputable def isCanonMax (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat) : Bool :=
  lex9F n0 n2 n1 n6 n8 n7 n3 n5 n4 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n2 n0 n1 n5 n3 n4 n8 n6 n7 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n2 n1 n0 n8 n7 n6 n5 n4 n3 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n1 n2 n0 n4 n5 n3 n7 n8 n6 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n1 n0 n2 n7 n6 n8 n4 n3 n5 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n6 n7 n8 n0 n1 n2 n3 n4 n5 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n6 n8 n7 n3 n5 n4 n0 n2 n1 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n8 n6 n7 n2 n0 n1 n5 n3 n4 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n8 n7 n6 n5 n4 n3 n2 n1 n0 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n7 n8 n6 n1 n2 n0 n4 n5 n3 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n7 n6 n8 n4 n3 n5 n1 n0 n2 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n3 n4 n5 n6 n7 n8 n0 n1 n2 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n3 n5 n4 n0 n2 n1 n6 n8 n7 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n5 n3 n4 n8 n6 n7 n2 n0 n1 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n5 n4 n3 n2 n1 n0 n8 n7 n6 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n4 n5 n3 n7 n8 n6 n1 n2 n0 n0 n1 n2 n3 n4 n5 n6 n7 n8 &&
  lex9F n4 n3 n5 n1 n0 n2 n7 n6 n8 n0 n1 n2 n3 n4 n5 n6 n7 n8

theorem isCanonMax_of_canonMax {n : Fin 9 → Nat} (h : CanonMax n) :
    isCanonMax (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) = true := by
  have hc : ∀ g ∈ orb18,
      lexLE [n (orbAct g.1 g.2.1 g.2.2 0), n (orbAct g.1 g.2.1 g.2.2 1),
             n (orbAct g.1 g.2.1 g.2.2 2), n (orbAct g.1 g.2.1 g.2.2 3),
             n (orbAct g.1 g.2.1 g.2.2 4), n (orbAct g.1 g.2.1 g.2.2 5),
             n (orbAct g.1 g.2.1 g.2.2 6), n (orbAct g.1 g.2.1 g.2.2 7),
             n (orbAct g.1 g.2.1 g.2.2 8)]
            [n 0, n 1, n 2, n 3, n 4, n 5, n 6, n 7, n 8] = true := h
  unfold isCanonMax
  simp only [lex9F_eq, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact hc (.a, .a, true)  (by decide)
  · exact hc (.a, .b, false) (by decide)
  · exact hc (.a, .b, true)  (by decide)
  · exact hc (.a, .c, false) (by decide)
  · exact hc (.a, .c, true)  (by decide)
  · exact hc (.b, .a, false) (by decide)
  · exact hc (.b, .a, true)  (by decide)
  · exact hc (.b, .b, false) (by decide)
  · exact hc (.b, .b, true)  (by decide)
  · exact hc (.b, .c, false) (by decide)
  · exact hc (.b, .c, true)  (by decide)
  · exact hc (.c, .a, false) (by decide)
  · exact hc (.c, .a, true)  (by decide)
  · exact hc (.c, .b, false) (by decide)
  · exact hc (.c, .b, true)  (by decide)
  · exact hc (.c, .c, false) (by decide)
  · exact hc (.c, .c, true)  (by decide)

theorem canonMax_max {n : Fin 9 → Nat} (h : CanonMax n) (t : Fin 9) : n t ≤ n 0 := by
  have ex : ∃ g ∈ orb18, orbAct g.1 g.2.1 g.2.2 0 = t := by
    revert t; decide
  obtain ⟨g, hg, h0⟩ := ex
  have hle := h g hg
  simp only [toList9, h0] at hle
  exact lexLE_head hle

theorem canonMax_n2_le_n1 {n : Fin 9 → Nat} (h : CanonMax n) : n 2 ≤ n 1 := by
  have hle := h (.a, .a, true) (by decide)
  have e : toList9 (fun t => n (orbAct .a .a true t)) =
      [n 0, n 2, n 1, n 6, n 8, n 7, n 3, n 5, n 4] := rfl
  rw [e] at hle
  change (if n 0 < n 0 then true else if n 0 = n 0 then
    lexLE [n 2, n 1, n 6, n 8, n 7, n 3, n 5, n 4] [n 1, n 2, n 3, n 4, n 5, n 6, n 7, n 8]
    else false) = true at hle
  simp only [Nat.lt_irrefl, ↓reduceIte] at hle
  exact lexLE_head hle

/-! ## Sorted nonzero shape (`sortNZ`, `Sorted`) and partition enumeration (`enumParts`) -/

/-- Insert `x` into a nondecreasing list. -/
def insN (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insN x ys

/-- Sorted nonzero entries of `l`. -/
def sortNZ : List Nat → List Nat
  | [] => []
  | y :: ys => if y = 0 then sortNZ ys else insN y (sortNZ ys)

theorem map_insertBy (n : Fin 9 → Nat) (t : Fin 9) :
    ∀ L : List (Fin 9), (insertBy n t L).map n = insN (n t) (L.map n)
  | [] => rfl
  | s :: ss => by
    show (if n t ≤ n s then t :: s :: ss else s :: insertBy n t ss).map n =
      insN (n t) (n s :: ss.map n)
    unfold insN
    by_cases h : n t ≤ n s
    · simp [h]
    · simp [h, map_insertBy n t ss]

theorem sortNZ_map (n : Fin 9 → Nat) :
    ∀ L : List (Fin 9),
      ((L.filter fun t => n t != 0).foldr (insertBy n) []).map n = sortNZ (L.map n)
  | [] => rfl
  | t :: L => by
    rw [List.map_cons, sortNZ]
    by_cases h : n t = 0
    · simp [h, sortNZ_map n L]
    · simp [h, map_insertBy, sortNZ_map n L]

theorem shapeOf_eq_sortNZ (n : Fin 9 → Nat) : shapeOf n = sortNZ (toList9 n) :=
  sortNZ_map n (List.finRange 9)

/-- Boolean nondecreasing check with all entries `≥ lo`. -/
def isSortedFrom (lo : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (lo ≤ x) && isSortedFrom x xs

theorem isSortedFrom_mono {lo lo' : Nat} (hle : lo ≤ lo') :
    ∀ {l : List Nat}, isSortedFrom lo' l = true → isSortedFrom lo l = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨Nat.le_trans hle h.1, h.2⟩

theorem mem_ge_of_isSortedFrom {lo : Nat} :
    ∀ {l : List Nat}, isSortedFrom lo l = true → ∀ x ∈ l, lo ≤ x
  | [], _, _, hx => by cases hx
  | y :: ys, h, x, hx => by
    simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.le_trans h.1 (mem_ge_of_isSortedFrom h.2 x hx)

theorem insN_sorted {lo x : Nat} (hx : lo ≤ x) :
    ∀ {l : List Nat}, isSortedFrom lo l = true → isSortedFrom lo (insN x l) = true
  | [], _ => by simp [insN, isSortedFrom, hx]
  | y :: ys, h => by
    simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold insN
    by_cases hxy : x ≤ y
    · simp [hxy, isSortedFrom, hx, h.2]
    · simp only [hxy, ↓reduceIte, isSortedFrom, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h.1, insN_sorted (by omega) h.2⟩

theorem sortNZ_sorted : ∀ l : List Nat, isSortedFrom 1 (sortNZ l) = true
  | [] => rfl
  | y :: ys => by
    unfold sortNZ
    by_cases hy : y = 0
    · simp [hy, sortNZ_sorted ys]
    · simp only [hy, ↓reduceIte]
      exact insN_sorted (by omega) (sortNZ_sorted ys)

theorem count_insN (x d : Nat) : ∀ l : List Nat, (insN x l).count d = (x :: l).count d
  | [] => rfl
  | y :: ys => by
    unfold insN
    by_cases hxy : x ≤ y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte, List.count_cons, count_insN x d ys]
      omega

theorem count_sortNZ (d : Nat) (hd : 0 < d) : ∀ l : List Nat, (sortNZ l).count d = l.count d
  | [] => rfl
  | y :: ys => by
    unfold sortNZ
    by_cases hy : y = 0
    · subst hy
      have hne : ((0 : Nat) == d) = false := beq_false_of_ne (by omega)
      simp [List.count_cons, hne, count_sortNZ d hd ys]
    · simp only [hy, ↓reduceIte, count_insN, List.count_cons, count_sortNZ d hd ys]

theorem length_insN (x : Nat) : ∀ l : List Nat, (insN x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    unfold insN
    by_cases hxy : x ≤ y
    · simp [hxy]
    · simp [hxy, length_insN x ys]

theorem length_sortNZ_le : ∀ l : List Nat, (sortNZ l).length ≤ l.length
  | [] => Nat.le_refl 0
  | y :: ys => by
    unfold sortNZ
    by_cases hy : y = 0
    · simp only [hy, ↓reduceIte, List.length_cons]; have := length_sortNZ_le ys; omega
    · simp only [hy, ↓reduceIte, length_insN, List.length_cons]; have := length_sortNZ_le ys; omega

theorem sum_insN (x : Nat) : ∀ l : List Nat, (insN x l).sum = x + l.sum
  | [] => rfl
  | y :: ys => by
    unfold insN
    by_cases hxy : x ≤ y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte, List.sum_cons, sum_insN x ys]; omega

theorem sum_sortNZ : ∀ l : List Nat, (sortNZ l).sum = l.sum
  | [] => rfl
  | y :: ys => by
    unfold sortNZ
    by_cases hy : y = 0
    · subst hy; simp [sum_sortNZ ys]
    · simp [hy, sum_insN, sum_sortNZ ys]

theorem sum_toList9 (n : Fin 9 → Nat) : (toList9 n).sum = sum9 n := by
  simp only [toList9, sum9, List.sum_cons, List.sum_nil]; omega

/-- Two sorted lists with equal multiplicities are equal. -/
theorem eq_of_isSortedFrom_count :
    ∀ {lo : Nat} {a b : List Nat},
      isSortedFrom lo a = true → isSortedFrom lo b = true →
      (∀ d, a.count d = b.count d) → a = b
  | _, [], [], _, _, _ => rfl
  | _, [], y :: ys, _, _, hc => by
    have h := hc y
    simp only [List.count_nil, List.count_cons, beq_self_eq_true, ↓reduceIte] at h
    omega
  | _, x :: xs, [], _, _, hc => by
    have h := hc x
    simp only [List.count_nil, List.count_cons, beq_self_eq_true, ↓reduceIte] at h
    omega
  | lo, x :: xs, y :: ys, ha, hb, hc => by
    simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    have hx_in_b : 0 < (y :: ys).count x := by
      rw [← hc x, List.count_cons_self]; omega
    have hy_in_a : 0 < (x :: xs).count y := by
      rw [hc y, List.count_cons_self]; omega
    have hxy : y ≤ x := mem_ge_of_isSortedFrom (by
      simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_refl y, hb.2⟩) x (List.count_pos_iff.mp hx_in_b)
    have hyx : x ≤ y := mem_ge_of_isSortedFrom (by
      simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_refl x, ha.2⟩) y (List.count_pos_iff.mp hy_in_a)
    have hxeq : x = y := Nat.le_antisymm hyx hxy
    subst hxeq
    congr 1
    apply eq_of_isSortedFrom_count ha.2 hb.2
    intro d
    have h := hc d
    simp only [List.count_cons] at h
    omega

/-- Helper loop enumerating parts `v, v + 1, ..., v + fuel - 1`. -/
def enumPartsLoop (rec : Nat → Nat → List (List Nat)) (rem v : Nat) : Nat → List (List Nat)
  | 0 => []
  | fuel + 1 =>
      (rec (rem - v) v).map (v :: ·) ++ enumPartsLoop rec rem (v + 1) fuel

/-- All nondecreasing partitions of `rem` into at most `maxLen` parts, each `≥ minV`. -/
def enumParts : Nat → Nat → Nat → List (List Nat)
  | 0, rem, _ => if rem = 0 then [[]] else []
  | maxLen + 1, rem, minV =>
      if rem = 0 then [[]]
      else if rem < minV then []
      else enumPartsLoop (enumParts maxLen) rem minV (rem + 1 - minV)

theorem mem_enumPartsLoop {rec : Nat → Nat → List (List Nat)} {rem v0 fuel v : Nat} {xs : List Nat}
    (hv1 : v0 ≤ v) (hv2 : v < v0 + fuel) (hxs : xs ∈ rec (rem - v) v) :
    v :: xs ∈ enumPartsLoop rec rem v0 fuel := by
  induction fuel generalizing v0 with
  | zero => omega
  | succ f ih =>
    unfold enumPartsLoop
    rw [List.mem_append]
    by_cases h : v = v0
    · subst h
      exact Or.inl (List.mem_map.mpr ⟨xs, hxs, rfl⟩)
    · exact Or.inr (ih (by omega) (by omega))

theorem mem_enumParts : ∀ {maxLen rem minV : Nat} {s : List Nat},
    isSortedFrom minV s = true → 1 ≤ minV → s.length ≤ maxLen → s.sum = rem →
    s ∈ enumParts maxLen rem minV
  | 0, rem, minV, [], _, _, _, hsum => by
    simp only [List.sum_nil] at hsum; subst hsum; simp [enumParts]
  | 0, _, _, _ :: _, _, _, hlen, _ => by simp at hlen
  | maxLen + 1, rem, minV, [], _, _, _, hsum => by
    simp only [List.sum_nil] at hsum; subst hsum; simp [enumParts]
  | maxLen + 1, rem, minV, v :: xs, hsort, hmin, hlen, hsum => by
    simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [List.sum_cons, List.length_cons] at hsum hlen
    have hv_ge : minV ≤ v := hsort.1
    have hv_le : v ≤ rem := by omega
    have hrem_pos : rem ≠ 0 := by omega
    have hrem_nlt : ¬ rem < minV := by omega
    unfold enumParts
    simp only [hrem_pos, hrem_nlt, ↓reduceIte]
    apply mem_enumPartsLoop hv_ge (by omega)
    exact mem_enumParts hsort.2 (by omega) (by omega) (by omega)

/-- Every 9-type profile of total `N` has its shape in `enumParts 9 N 1`. -/
theorem mem_enumParts_shapeOf {N : Nat} {n : Fin 9 → Nat} (hsum : sum9 n = N) :
    shapeOf n ∈ enumParts 9 N 1 := by
  rw [shapeOf_eq_sortNZ]
  apply mem_enumParts (sortNZ_sorted _) (Nat.le_refl 1)
  · exact length_sortNZ_le (toList9 n)
  · rw [sum_sortNZ, sum_toList9, hsum]

/-! ## Base-16 exact multiset hash (`shapeKey`) and `KeyTree` BST -/

/-- `w16 x = if x = 0 then 0 else 16 ^ (x - 1)` with unrolled fast cases for `x ≤ 28`. -/
def w16 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 16
  | 3 => 256
  | 4 => 4096
  | 5 => 65536
  | 6 => 1048576
  | 7 => 16777216
  | 8 => 268435456
  | 9 => 4294967296
  | 10 => 68719476736
  | 11 => 1099511627776
  | 12 => 17592186044416
  | 13 => 281474976710656
  | 14 => 4503599627370496
  | 15 => 72057594037927936
  | 16 => 1152921504606846976
  | 17 => 18446744073709551616
  | 18 => 295147905179352825856
  | 19 => 4722366482869645213696
  | 20 => 75557863725914323419136
  | 21 => 1208925819614629174706176
  | 22 => 19342813113834066795298816
  | 23 => 309485009821345068724781056
  | 24 => 4951760157141521099596496896
  | 25 => 79228162514264337593543950336
  | 26 => 1267650600228229401496703205376
  | 27 => 20282409603651670423947251286016
  | 28 => 324518553658426726783156020576256
  | n + 1 => Nat.pow 16 n

theorem w16_eq : ∀ x : Nat, w16 x = if x = 0 then 0 else 16 ^ (x - 1) := by
  intro x
  match x with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => decide
  | n + 29 =>
    show Nat.pow 16 (n + 28) = if n + 29 = 0 then 0 else 16 ^ (n + 29 - 1)
    simp only [show n + 29 ≠ 0 by omega, ↓reduceIte, show n + 29 - 1 = n + 28 by omega]
    rfl

/-- Base-16 multiset hash of a list of natural numbers (ignoring zeros). -/
def shapeKey (l : List Nat) : Nat := (l.map w16).sum

theorem shapeKey_insN (x : Nat) : ∀ l : List Nat, shapeKey (insN x l) = w16 x + shapeKey l
  | [] => by simp [shapeKey, insN]
  | y :: ys => by
    unfold insN
    by_cases hxy : x ≤ y
    · simp [hxy, shapeKey]
    · simp only [hxy, ↓reduceIte, shapeKey, List.map_cons, List.sum_cons]
      have ih := shapeKey_insN x ys
      unfold shapeKey at ih
      omega

theorem shapeKey_sortNZ : ∀ l : List Nat, shapeKey (sortNZ l) = shapeKey l
  | [] => rfl
  | y :: ys => by
    unfold sortNZ
    by_cases hy : y = 0
    · subst hy; simp only [↓reduceIte, shapeKey_sortNZ ys]; simp [shapeKey, w16]
    · simp only [hy, ↓reduceIte, shapeKey_insN, shapeKey_sortNZ ys]; simp [shapeKey]

/-- Sum of `w16` over elements strictly less than `d`, equal to `d`, and strictly greater than `d`. -/
theorem shapeKey_decomp (d : Nat) (hd : 1 ≤ d) :
    ∀ l : List Nat,
      ∃ lo hi : Nat,
        lo ≤ l.length * (16 ^ (d - 1) / 16) ∧
        shapeKey l = lo + l.count d * 16 ^ (d - 1) + hi * 16 ^ d
  | [] => ⟨0, 0, by simp, by simp [shapeKey]⟩
  | x :: xs => by
    obtain ⟨lo, hi, hlo, heq⟩ := shapeKey_decomp d hd xs
    have hsk : shapeKey (x :: xs) = w16 x + shapeKey xs := by
      simp [shapeKey]
    rw [hsk, heq, w16_eq, List.count_cons]
    by_cases hx0 : x = 0
    · subst hx0
      have hne : ((0 : Nat) == d) = false := beq_false_of_ne (by omega)
      refine ⟨lo, hi, ?_, ?_⟩
      · simp only [List.length_cons, Nat.succ_mul]; exact Nat.le_trans hlo (Nat.le_add_right _ _)
      · simp only [↓reduceIte, hne, Bool.false_eq_true, Nat.zero_add, Nat.add_zero]
    · simp only [hx0, ↓reduceIte]
      by_cases hlt : x < d
      · have hne : (x == d) = false := beq_false_of_ne (by omega)
        have hd2 : 2 ≤ d := by omega
        have hpow_le : 16 ^ (x - 1) ≤ 16 ^ (d - 1) / 16 := by
          have h1 : d - 1 = (d - 2) + 1 := by omega
          rw [h1, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        refine ⟨16 ^ (x - 1) + lo, hi, ?_, ?_⟩
        · simp only [List.length_cons, Nat.succ_mul]
          rw [Nat.add_comm (16 ^ (x - 1)) lo]
          exact Nat.add_le_add hlo hpow_le
        · simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      · by_cases heqd : x = d
        · subst heqd
          refine ⟨lo, hi, ?_, ?_⟩
          · simp only [List.length_cons, Nat.succ_mul]; exact Nat.le_trans hlo (Nat.le_add_right _ _)
          · simp only [beq_self_eq_true, ↓reduceIte, Nat.add_mul, Nat.one_mul]; omega
        · have hgt : d < x := by omega
          have hne : (x == d) = false := beq_false_of_ne (by omega)
          have hpow_mul : 16 ^ (x - 1) = 16 ^ (x - 1 - d) * 16 ^ d := by
            rw [← Nat.pow_add, show x - 1 - d + d = x - 1 by omega]
          refine ⟨lo, 16 ^ (x - 1 - d) + hi, ?_, ?_⟩
          · simp only [List.length_cons, Nat.succ_mul]; exact Nat.le_trans hlo (Nat.le_add_right _ _)
          · simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hpow_mul, Nat.add_mul]
            omega

/-- Base-16 digit extraction: for any list of length `≤ 9`, the `(d - 1)`-th hex digit of
`shapeKey l` equals `l.count d` for every `d ≥ 1`. -/
theorem shapeKey_digit_eq {l : List Nat} (hlen : l.length ≤ 9) {d : Nat} (hd : 1 ≤ d) :
    (shapeKey l / 16 ^ (d - 1)) % 16 = l.count d := by
  obtain ⟨lo, hi, hlo, heq⟩ := shapeKey_decomp d hd l
  have hpow_pos : 0 < 16 ^ (d - 1) := Nat.pow_pos (by decide)
  have hlo_lt : lo < 16 ^ (d - 1) := by
    have hdiv : 16 ^ (d - 1) / 16 * 16 ≤ 16 ^ (d - 1) := Nat.div_mul_le_self _ 16
    have h9 : l.length * (16 ^ (d - 1) / 16) ≤ 9 * (16 ^ (d - 1) / 16) :=
      Nat.mul_le_mul_right _ hlen
    omega
  have hcnt_lt : l.count d < 16 := by
    have := List.count_le_length (a := d) (l := l)
    omega
  have hpowd : 16 ^ d = 16 * 16 ^ (d - 1) := by
    have h1 : d = (d - 1) + 1 := by omega
    conv => lhs; rw [h1]
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [heq, hpowd,
    show lo + l.count d * 16 ^ (d - 1) + hi * (16 * 16 ^ (d - 1)) =
      lo + (l.count d + hi * 16) * 16 ^ (d - 1) by
      rw [Nat.add_mul, Nat.mul_assoc]; omega]
  rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcnt_lt]

/-- **Injectivity of `shapeKey`** on sorted positive lists of length `≤ 9`. -/
theorem shapeKey_inj {a b : List Nat}
    (ha : isSortedFrom 1 a = true) (hb : isSortedFrom 1 b = true)
    (hla : a.length ≤ 9) (hlb : b.length ≤ 9)
    (hkey : shapeKey a = shapeKey b) : a = b := by
  apply eq_of_isSortedFrom_count ha hb
  intro d
  by_cases hd0 : d = 0
  · subst hd0
    have hca : a.count 0 = 0 := List.count_eq_zero.mpr fun h0 => by
      have := mem_ge_of_isSortedFrom ha 0 h0; omega
    have hcb : b.count 0 = 0 := List.count_eq_zero.mpr fun h0 => by
      have := mem_ge_of_isSortedFrom hb 0 h0; omega
    rw [hca, hcb]
  · rw [← shapeKey_digit_eq hla (by omega), ← shapeKey_digit_eq hlb (by omega), hkey]

/-- Balanced binary search tree mapping `shapeKey s` to `s : List Nat`.
`hasKey` inspects only the numeric key `k`, never touching `v` or allocating lists at runtime. -/
inductive KeyTree where
  | leaf
  | node (l : KeyTree) (k : Nat) (v : List Nat) (r : KeyTree)

/-- Fast key-only lookup in `KeyTree`. -/
noncomputable def KeyTree.hasKey (t : KeyTree) (key : Nat) : Bool :=
  KeyTree.rec (motive := fun _ => Nat → Bool)
    (fun _ => false)
    (fun _ k _ _ ihl ihr key =>
      Bool.rec (Bool.rec (ihr key) true (Nat.beq key k)) (ihl key) (Nat.ble (Nat.add key 1) k))
    t key

/-- All shapes stored in `KeyTree`. -/
def KeyTree.vals : KeyTree → List (List Nat)
  | .leaf => []
  | .node l _ v r => l.vals ++ v :: r.vals

/-- One-time structural validity check on `KeyTree`: every stored value `v` is a sorted positive
list of length `≤ 9` whose `shapeKey v` matches its node key `k`. -/
def KeyTree.valid : KeyTree → Bool
  | .leaf => true
  | .node l k v r =>
      decide (v.length ≤ 9) && isSortedFrom 1 v && decide (shapeKey v = k) && l.valid && r.valid

theorem KeyTree.hasKey_sound {t : KeyTree} (hv : t.valid = true) {key : Nat}
    (h : t.hasKey key = true) :
    ∃ v ∈ t.vals, isSortedFrom 1 v = true ∧ v.length ≤ 9 ∧ shapeKey v = key := by
  induction t with
  | leaf => cases h
  | node l k v r ihl ihr =>
    simp only [KeyTree.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hlen, hsort⟩, hkv⟩, hlv⟩, hrv⟩ := hv
    have e : (KeyTree.node l k v r).hasKey key =
        if key + 1 ≤ k then l.hasKey key else if key = k then true else r.hasKey key := by
      show (Bool.rec (Bool.rec (r.hasKey key) true (Nat.beq key k)) (l.hasKey key)
        (Nat.ble (key + 1) k) : Bool) = _
      rw [brec_ble, brec_beq]
    rw [e] at h
    by_cases hlt : key + 1 ≤ k
    · rw [ite_eq_left hlt] at h
      obtain ⟨w, hw, hs, hl, hk⟩ := ihl hlv h
      exact ⟨w, List.mem_append.mpr (Or.inl hw), hs, hl, hk⟩
    · rw [ite_eq_right hlt] at h
      by_cases heq : key = k
      · subst heq
        exact ⟨v, List.mem_append.mpr (Or.inr List.mem_cons_self), hsort, hlen, hkv⟩
      · rw [ite_eq_right heq] at h
        obtain ⟨w, hw, hs, hl, hk⟩ := ihr hrv h
        exact ⟨w, List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hw)), hs, hl, hk⟩

/-- If `t.valid = true` and `t.hasKey (shapeKey (toList9 b)) = true`, then `shapeOf b ∈ t.vals`. -/
theorem mem_vals_of_hasKey {t : KeyTree} (hv : t.valid = true) {b : Fin 9 → Nat}
    (h : t.hasKey (shapeKey (toList9 b)) = true) : shapeOf b ∈ t.vals := by
  obtain ⟨v, hvm, hvs, hvl, hvk⟩ := KeyTree.hasKey_sound hv h
  have heq : shapeOf b = v := by
    rw [shapeOf_eq_sortNZ]
    apply shapeKey_inj (sortNZ_sorted _) hvs (length_sortNZ_le _) hvl
    rw [shapeKey_sortNZ, hvk]
  rwa [heq]

/-- Same lemma directly for a sorted positive list `s` of length `≤ 9`. -/
theorem mem_vals_of_hasKey_sorted {t : KeyTree} (hv : t.valid = true) {s : List Nat}
    (hs : isSortedFrom 1 s = true) (hl : s.length ≤ 9) (h : t.hasKey (shapeKey s) = true) :
    s ∈ t.vals := by
  obtain ⟨v, hvm, hvs, hvl, hvk⟩ := KeyTree.hasKey_sound hv h
  have heq : s = v := shapeKey_inj hs hvs hl hvl hvk.symm
  rwa [heq]

/-- One-line partition-completeness check: every partition of `N` into `≤ 9` positive parts is
either in `goodTree` or in `badShapes`. -/
noncomputable def allPartsCovered (N : Nat) (goodTree : KeyTree) (badShapes : List (List Nat)) : Bool :=
  (enumParts 9 N 1).all fun s => goodTree.hasKey (shapeKey s) || badShapes.contains s

theorem shapeOf_mem_good_or_bad {N : Nat} {goodTree : KeyTree} {badShapes : List (List Nat)}
    (hv : goodTree.valid = true)
    (hcov : allPartsCovered N goodTree badShapes = true)
    {n : Fin 9 → Nat} (hsum : sum9 n = N) :
    shapeOf n ∈ goodTree.vals ∨ shapeOf n ∈ badShapes := by
  have hmem := mem_enumParts_shapeOf hsum
  have hall := List.all_eq_true.mp hcov (shapeOf n) hmem
  rcases Bool.or_eq_true_iff.mp hall with hg | hb
  · refine Or.inl ?_
    rw [shapeOf_eq_sortNZ] at hg ⊢
    exact mem_vals_of_hasKey_sorted hv (sortNZ_sorted _) (length_sortNZ_le _) hg
  · exact Or.inr (List.elem_iff.mp hb)

/-! ## Fast coalescing checkers (`checkMerge2` & `checkCoalU`) and soundness -/

/-- Kernel-fast `bal p φ c` assuming `φ < 3`. -/
noncomputable def balF (p φ c : Nat) : Nat :=
  Nat.add (Nat.div p 3)
    (Bool.rec 1 0 (Nat.ble (Nat.mod p 3) (Nat.mod (Nat.sub (Nat.add c 3) φ) 3)))

theorem balF_eq (p φ c : Nat) (hφ : φ < 3) : balF p φ c = bal p φ c := by
  unfold balF bal
  simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq, nat_mod_eq, Nat.mod_eq_of_lt hφ, brec_ble]
  by_cases h : (c + 3 - φ) % 3 < p % 3
  · have hn : ¬ p % 3 ≤ (c + 3 - φ) % 3 := by omega
    simp [h, hn]
  · have hle : p % 3 ≤ (c + 3 - φ) % 3 := by omega
    simp [h, hle]

/-- `min a b` via `Nat.sub`. -/
def mn (a b : Nat) : Nat := Nat.sub a (Nat.sub a b)

theorem mn_eq (a b : Nat) : mn a b = min a b := by
  unfold mn; simp only [Nat.sub_eq]; omega

/-- Kernel-fast `lo3`. -/
def lo3F (h0 h1 h2 m0 m1 m2 p : Nat) : Nat :=
  Nat.add (Nat.add (Nat.sub (Nat.add h0 m0) p) (Nat.sub (Nat.add h1 m1) p))
    (Nat.sub (Nat.add h2 m2) p)

/-- Kernel-fast `hi3`. -/
def hi3F (h0 h1 h2 m0 m1 m2 : Nat) : Nat :=
  Nat.add (Nat.add (mn h0 m0) (mn h1 m1)) (mn h2 m2)

theorem lo3F_eq (h0 h1 h2 m0 m1 m2 p : Nat) :
    lo3F h0 h1 h2 m0 m1 m2 p = lo3 (h0, h1, h2) (m0, m1, m2) p := rfl

theorem hi3F_eq (h0 h1 h2 m0 m1 m2 : Nat) :
    hi3F h0 h1 h2 m0 m1 m2 = hi3 (h0, h1, h2) (m0, m1, m2) := by
  simp only [hi3F, hi3, Nat.add_eq, mn_eq]

/-- Helper `lo3` / `hi3` exact identities for a pure (single-color) histogram. -/
theorem lo3_pure0 (p φ : Nat) : lo3 (p, 0, 0) (balVec p φ) p = bal p φ 0 := by
  have hs := bal_sum p φ; simp only [lo3, balVec]; omega

theorem lo3_pure1 (p φ : Nat) : lo3 (0, p, 0) (balVec p φ) p = bal p φ 1 := by
  have hs := bal_sum p φ; simp only [lo3, balVec]; omega

theorem lo3_pure2 (p φ : Nat) : lo3 (0, 0, p) (balVec p φ) p = bal p φ 2 := by
  have hs := bal_sum p φ; simp only [lo3, balVec]; omega

theorem hi3_pure0 (p φ : Nat) : hi3 (p, 0, 0) (balVec p φ) = bal p φ 0 := by
  have hs := bal_sum p φ; simp only [hi3, balVec]; omega

theorem hi3_pure1 (p φ : Nat) : hi3 (0, p, 0) (balVec p φ) = bal p φ 1 := by
  have hs := bal_sum p φ; simp only [hi3, balVec]; omega

theorem hi3_pure2 (p φ : Nat) : hi3 (0, 0, p) (balVec p φ) = bal p φ 2 := by
  have hs := bal_sum p φ; simp only [hi3, balVec]; omega

theorem lo3_zero (φ : Nat) : lo3 (0, 0, 0) (balVec 0 φ) 0 = 0 := by
  have hs := bal_sum 0 φ; simp only [lo3, balVec]; omega

theorem hi3_zero (φ : Nat) : hi3 (0, 0, 0) (balVec 0 φ) = 0 := by
  have hs := bal_sum 0 φ; simp only [hi3, balVec]; omega

/-- Row/col histogram helper for a block `b` under arbitrary `β : Fin 9 → Fin 9`. -/
def rowSum (n : Fin 9 → Nat) (β : Fin 9 → Fin 9) (b : Fin 9) (r : Nat) : Nat :=
  sum9 fun t => if β t = b ∧ t.val / 3 = r then n t else 0

def colSum (n : Fin 9 → Nat) (β : Fin 9 → Fin 9) (b : Fin 9) (c : Nat) : Nat :=
  sum9 fun t => if β t = b ∧ t.val % 3 = c then n t else 0

theorem blockSize_eq_rows (n : Fin 9 → Nat) (β : Fin 9 → Fin 9) (b : Fin 9) :
    blockSize n β b = rowSum n β b 0 + rowSum n β b 1 + rowSum n β b 2 := by
  simp only [blockSize, rowSum, ← sum9_add]
  apply sum9_congr; intro t
  have ht : t.val / 3 = 0 ∨ t.val / 3 = 1 ∨ t.val / 3 = 2 := by omega
  rcases ht with h | h | h <;> by_cases hb : β t = b <;> simp [h, hb]

theorem blockHist_j0 (n : Fin 9 → Nat) (β : Fin 9 → Fin 9) (b : Fin 9) (d : Digit) :
    blockHist n β (shiftLetter 0 d) b =
      match d with
      | .a => (blockSize n β b, 0, 0)
      | .b => (0, blockSize n β b, 0)
      | .c => (0, 0, blockSize n β b) := by
  have hs : ∀ t : Fin 9, shiftLetter 0 d t = d := fun t => by
    simp [shiftLetter, typeLetter, ofCode, addDigit_a_left]
  cases d <;> simp only [blockHist, blockSize, hs, reduceCtorEq, and_false, and_true, ↓reduceIte] <;> rfl

theorem blockHist_j1 (n : Fin 9 → Nat) (β : Fin 9 → Fin 9) (b : Fin 9) (d : Digit) :
    blockHist n β (shiftLetter 1 d) b =
      match d with
      | .a => (rowSum n β b 0, rowSum n β b 1, rowSum n β b 2)
      | .b => (rowSum n β b 2, rowSum n β b 0, rowSum n β b 1)
      | .c => (rowSum n β b 1, rowSum n β b 2, rowSum n β b 0) := by
  have h1 : ∀ (d cd : Digit) (t : Fin 9),
      (shiftLetter 1 d t = cd) ↔ (t.val / 3 =
        match d, cd with
        | .a, .a => 0 | .a, .b => 1 | .a, .c => 2
        | .b, .a => 2 | .b, .b => 0 | .b, .c => 1
        | .c, .a => 1 | .c, .b => 2 | .c, .c => 0) := by
    intro d cd t; revert t; cases d <;> cases cd <;> decide
  cases d <;>
    simp only [blockHist, rowSum, h1]

theorem blockHist_j2 (n : Fin 9 → Nat) (β : Fin 9 → Fin 9) (b : Fin 9) (d : Digit) :
    blockHist n β (shiftLetter 2 d) b =
      match d with
      | .a => (colSum n β b 0, colSum n β b 1, colSum n β b 2)
      | .b => (colSum n β b 2, colSum n β b 0, colSum n β b 1)
      | .c => (colSum n β b 1, colSum n β b 2, colSum n β b 0) := by
  have h2 : ∀ (d cd : Digit) (t : Fin 9),
      (shiftLetter 2 d t = cd) ↔ (t.val % 3 =
        match d, cd with
        | .a, .a => 0 | .a, .b => 1 | .a, .c => 2
        | .b, .a => 2 | .b, .b => 0 | .b, .c => 1
        | .c, .a => 1 | .c, .b => 2 | .c, .c => 0) := by
    intro d cd t; revert t; cases d <;> cases cd <;> decide
  cases d <;>
    simp only [blockHist, colSum, h2]

/-- General `FirstBands` criterion in terms of the 15 block-summed bounds. -/
theorem firstBands_of_bounds {k : Nat} (n : Fin 9 → Nat) (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat)
    (hk0 : k ≤ sum9 (fun b => bal (blockSize n β b) (φ b) 0) ∧
           sum9 (fun b => bal (blockSize n β b) (φ b) 0) ≤ k + 1)
    (hk1 : k ≤ sum9 (fun b => bal (blockSize n β b) (φ b) 1) ∧
           sum9 (fun b => bal (blockSize n β b) (φ b) 1) ≤ k + 1)
    (hk2 : k ≤ sum9 (fun b => bal (blockSize n β b) (φ b) 2) ∧
           sum9 (fun b => bal (blockSize n β b) (φ b) 2) ≤ k + 1)
    (hr0 : k - 1 ≤ sum9 (fun b => lo3 (rowSum n β b 0, rowSum n β b 1, rowSum n β b 2)
                                      (balVec (blockSize n β b) (φ b)) (blockSize n β b)) ∧
           sum9 (fun b => hi3 (rowSum n β b 0, rowSum n β b 1, rowSum n β b 2)
                              (balVec (blockSize n β b) (φ b))) ≤ k + 2)
    (hr1 : k - 1 ≤ sum9 (fun b => lo3 (rowSum n β b 2, rowSum n β b 0, rowSum n β b 1)
                                      (balVec (blockSize n β b) (φ b)) (blockSize n β b)) ∧
           sum9 (fun b => hi3 (rowSum n β b 2, rowSum n β b 0, rowSum n β b 1)
                              (balVec (blockSize n β b) (φ b))) ≤ k + 2)
    (hr2 : k - 1 ≤ sum9 (fun b => lo3 (rowSum n β b 1, rowSum n β b 2, rowSum n β b 0)
                                      (balVec (blockSize n β b) (φ b)) (blockSize n β b)) ∧
           sum9 (fun b => hi3 (rowSum n β b 1, rowSum n β b 2, rowSum n β b 0)
                              (balVec (blockSize n β b) (φ b))) ≤ k + 2)
    (hc0 : k - 2 ≤ sum9 (fun b => lo3 (colSum n β b 0, colSum n β b 1, colSum n β b 2)
                                      (balVec (blockSize n β b) (φ b)) (blockSize n β b)) ∧
           sum9 (fun b => hi3 (colSum n β b 0, colSum n β b 1, colSum n β b 2)
                              (balVec (blockSize n β b) (φ b))) ≤ k + 3)
    (hc1 : k - 2 ≤ sum9 (fun b => lo3 (colSum n β b 2, colSum n β b 0, colSum n β b 1)
                                      (balVec (blockSize n β b) (φ b)) (blockSize n β b)) ∧
           sum9 (fun b => hi3 (colSum n β b 2, colSum n β b 0, colSum n β b 1)
                              (balVec (blockSize n β b) (φ b))) ≤ k + 3)
    (hc2 : k - 2 ≤ sum9 (fun b => lo3 (colSum n β b 1, colSum n β b 2, colSum n β b 0)
                                      (balVec (blockSize n β b) (φ b)) (blockSize n β b)) ∧
           sum9 (fun b => hi3 (colSum n β b 1, colSum n β b 2, colSum n β b 0)
                              (balVec (blockSize n β b) (φ b))) ≤ k + 3) :
    FirstBands k n β (fun b => balVec (blockSize n β b) (φ b)) := by
  intro j hj3 d
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · cases d
    · simp only [blockHist_j0, lo3_pure0, hi3_pure0]; omega
    · simp only [blockHist_j0, lo3_pure1, hi3_pure1]; omega
    · simp only [blockHist_j0, lo3_pure2, hi3_pure2]; omega
  · cases d
    · simp only [blockHist_j1]; omega
    · simp only [blockHist_j1]; omega
    · simp only [blockHist_j1]; omega
  · cases d
    · simp only [blockHist_j2]; omega
    · simp only [blockHist_j2]; omega
    · simp only [blockHist_j2]; omega

/-! ### General 9-block coalescing checker (`checkCoalU`) -/

/-- One block step of `checkCoalU`, accumulating the 15 band sums and `shapeKey`. -/
noncomputable def addBlock (b l0 l1 l2 l3 l4 l5 l6 l7 l8 p n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat)
    (k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key : Nat)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  let v0 := Bool.rec 0 n0 (Nat.beq l0 b)
  let v1 := Bool.rec 0 n1 (Nat.beq l1 b)
  let v2 := Bool.rec 0 n2 (Nat.beq l2 b)
  let v3 := Bool.rec 0 n3 (Nat.beq l3 b)
  let v4 := Bool.rec 0 n4 (Nat.beq l4 b)
  let v5 := Bool.rec 0 n5 (Nat.beq l5 b)
  let v6 := Bool.rec 0 n6 (Nat.beq l6 b)
  let v7 := Bool.rec 0 n7 (Nat.beq l7 b)
  let v8 := Bool.rec 0 n8 (Nat.beq l8 b)
  let r0 := Nat.add (Nat.add v0 v1) v2
  let r1 := Nat.add (Nat.add v3 v4) v5
  let r2 := Nat.add (Nat.add v6 v7) v8
  let sz := Nat.add (Nat.add r0 r1) r2
  Bool.rec (
    let c0 := Nat.add (Nat.add v0 v3) v6
    let c1 := Nat.add (Nat.add v1 v4) v7
    let c2 := Nat.add (Nat.add v2 v5) v8
    let m0 := balF sz p 0
    let m1 := balF sz p 1
    let m2 := balF sz p 2
    cont
      (Nat.add k0 m0) (Nat.add k1 m1) (Nat.add k2 m2)
      (Nat.add r0l (lo3F r0 r1 r2 m0 m1 m2 sz))
      (Nat.add r1l (lo3F r2 r0 r1 m0 m1 m2 sz))
      (Nat.add r2l (lo3F r1 r2 r0 m0 m1 m2 sz))
      (Nat.add r0h (hi3F r0 r1 r2 m0 m1 m2))
      (Nat.add r1h (hi3F r2 r0 r1 m0 m1 m2))
      (Nat.add r2h (hi3F r1 r2 r0 m0 m1 m2))
      (Nat.add c0l (lo3F c0 c1 c2 m0 m1 m2 sz))
      (Nat.add c1l (lo3F c2 c0 c1 m0 m1 m2 sz))
      (Nat.add c2l (lo3F c1 c2 c0 m0 m1 m2 sz))
      (Nat.add c0h (hi3F c0 c1 c2 m0 m1 m2))
      (Nat.add c1h (hi3F c2 c0 c1 m0 m1 m2))
      (Nat.add c2h (hi3F c1 c2 c0 m0 m1 m2))
      (Nat.add key (w16 sz))
  ) (cont k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key) (Nat.beq sz 0)

/-- General 9-block coalescing checker for arbitrary `(β, φ)` packed into `code`
(9 base-9 digits for `β 0..8`, then 9 base-3 digits for `φ 0..8`). -/
noncomputable def checkCoalU (tree : KeyTree) (k n0 n1 n2 n3 n4 n5 n6 n7 n8 code : Nat) : Bool :=
  let l0 := Nat.mod code 9; let c1 := Nat.div code 9
  let l1 := Nat.mod c1 9; let c2 := Nat.div c1 9
  let l2 := Nat.mod c2 9; let c3 := Nat.div c2 9
  let l3 := Nat.mod c3 9; let c4 := Nat.div c3 9
  let l4 := Nat.mod c4 9; let c5 := Nat.div c4 9
  let l5 := Nat.mod c5 9; let c6 := Nat.div c5 9
  let l6 := Nat.mod c6 9; let c7 := Nat.div c6 9
  let l7 := Nat.mod c7 9; let c8 := Nat.div c7 9
  let l8 := Nat.mod c8 9; let c9 := Nat.div c8 9
  let p0 := Nat.mod c9 3; let d1 := Nat.div c9 3
  let p1 := Nat.mod d1 3; let d2 := Nat.div d1 3
  let p2 := Nat.mod d2 3; let d3 := Nat.div d2 3
  let p3 := Nat.mod d3 3; let d4 := Nat.div d3 3
  let p4 := Nat.mod d4 3; let d5 := Nat.div d4 3
  let p5 := Nat.mod d5 3; let d6 := Nat.div d5 3
  let p6 := Nat.mod d6 3; let d7 := Nat.div d6 3
  let p7 := Nat.mod d7 3; let p8 := Nat.mod (Nat.div d7 3) 3
  addBlock 0 l0 l1 l2 l3 l4 l5 l6 l7 l8 p0 n0 n1 n2 n3 n4 n5 n6 n7 n8 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 fun
    k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key =>
  addBlock 1 l0 l1 l2 l3 l4 l5 l6 l7 l8 p1 n0 n1 n2 n3 n4 n5 n6 n7 n8 k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key fun
    k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key =>
  addBlock 2 l0 l1 l2 l3 l4 l5 l6 l7 l8 p2 n0 n1 n2 n3 n4 n5 n6 n7 n8 k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key fun
    k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key =>
  addBlock 3 l0 l1 l2 l3 l4 l5 l6 l7 l8 p3 n0 n1 n2 n3 n4 n5 n6 n7 n8 k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key fun
    k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key =>
  addBlock 4 l0 l1 l2 l3 l4 l5 l6 l7 l8 p4 n0 n1 n2 n3 n4 n5 n6 n7 n8 k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key fun
    k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key =>
  addBlock 5 l0 l1 l2 l3 l4 l5 l6 l7 l8 p5 n0 n1 n2 n3 n4 n5 n6 n7 n8 k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key fun
    k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key =>
  addBlock 6 l0 l1 l2 l3 l4 l5 l6 l7 l8 p6 n0 n1 n2 n3 n4 n5 n6 n7 n8 k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key fun
    k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key =>
  addBlock 7 l0 l1 l2 l3 l4 l5 l6 l7 l8 p7 n0 n1 n2 n3 n4 n5 n6 n7 n8 k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key fun
    k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key =>
  addBlock 8 l0 l1 l2 l3 l4 l5 l6 l7 l8 p8 n0 n1 n2 n3 n4 n5 n6 n7 n8 k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key fun
    k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key =>
  let km1 := Nat.sub k 1
  let km2 := Nat.sub k 2
  let kp1 := Nat.add k 1
  let kp2 := Nat.add k 2
  let kp3 := Nat.add k 3
  Nat.ble k k0 && Nat.ble k0 kp1 &&
  Nat.ble k k1 && Nat.ble k1 kp1 &&
  Nat.ble k k2 && Nat.ble k2 kp1 &&
  Nat.ble km1 r0l && Nat.ble r0h kp2 &&
  Nat.ble km1 r1l && Nat.ble r1h kp2 &&
  Nat.ble km1 r2l && Nat.ble r2h kp2 &&
  Nat.ble km2 c0l && Nat.ble c0h kp3 &&
  Nat.ble km2 c1l && Nat.ble c1h kp3 &&
  Nat.ble km2 c2l && Nat.ble c2h kp3 &&
  tree.hasKey key

theorem addBlock_eq (n : Fin 9 → Nat) (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat) (b : Fin 9)
    (hφ : φ b < 3) (k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key : Nat)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    addBlock b.val (β 0).val (β 1).val (β 2).val (β 3).val (β 4).val (β 5).val (β 6).val (β 7).val (β 8).val
      (φ b) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8)
      k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont =
    cont
      (k0 + bal (blockSize n β b) (φ b) 0)
      (k1 + bal (blockSize n β b) (φ b) 1)
      (k2 + bal (blockSize n β b) (φ b) 2)
      (r0l + lo3 (rowSum n β b 0, rowSum n β b 1, rowSum n β b 2) (balVec (blockSize n β b) (φ b)) (blockSize n β b))
      (r1l + lo3 (rowSum n β b 2, rowSum n β b 0, rowSum n β b 1) (balVec (blockSize n β b) (φ b)) (blockSize n β b))
      (r2l + lo3 (rowSum n β b 1, rowSum n β b 2, rowSum n β b 0) (balVec (blockSize n β b) (φ b)) (blockSize n β b))
      (r0h + hi3 (rowSum n β b 0, rowSum n β b 1, rowSum n β b 2) (balVec (blockSize n β b) (φ b)))
      (r1h + hi3 (rowSum n β b 2, rowSum n β b 0, rowSum n β b 1) (balVec (blockSize n β b) (φ b)))
      (r2h + hi3 (rowSum n β b 1, rowSum n β b 2, rowSum n β b 0) (balVec (blockSize n β b) (φ b)))
      (c0l + lo3 (colSum n β b 0, colSum n β b 1, colSum n β b 2) (balVec (blockSize n β b) (φ b)) (blockSize n β b))
      (c1l + lo3 (colSum n β b 2, colSum n β b 0, colSum n β b 1) (balVec (blockSize n β b) (φ b)) (blockSize n β b))
      (c2l + lo3 (colSum n β b 1, colSum n β b 2, colSum n β b 0) (balVec (blockSize n β b) (φ b)) (blockSize n β b))
      (c0h + hi3 (colSum n β b 0, colSum n β b 1, colSum n β b 2) (balVec (blockSize n β b) (φ b)))
      (c1h + hi3 (colSum n β b 2, colSum n β b 0, colSum n β b 1) (balVec (blockSize n β b) (φ b)))
      (c2h + hi3 (colSum n β b 1, colSum n β b 2, colSum n β b 0) (balVec (blockSize n β b) (φ b)))
      (key + w16 (blockSize n β b)) := by
  have hv : ∀ t : Fin 9, (Bool.rec 0 (n t) (Nat.beq (β t).val b.val) : Nat) =
      if β t = b then n t else 0 := fun t => by
    rw [brec_beq]; simp [Fin.ext_iff]
  have hfin : (0 : Fin 9).val = 0 ∧ (1 : Fin 9).val = 1 ∧ (2 : Fin 9).val = 2 ∧
      (3 : Fin 9).val = 3 ∧ (4 : Fin 9).val = 4 ∧ (5 : Fin 9).val = 5 ∧
      (6 : Fin 9).val = 6 ∧ (7 : Fin 9).val = 7 ∧ (8 : Fin 9).val = 8 := by decide
  have hr0 : (if β 0 = b then n 0 else 0) + (if β 1 = b then n 1 else 0) + (if β 2 = b then n 2 else 0) =
      rowSum n β b 0 := by simp [rowSum, sum9, hfin]
  have hr1 : (if β 3 = b then n 3 else 0) + (if β 4 = b then n 4 else 0) + (if β 5 = b then n 5 else 0) =
      rowSum n β b 1 := by simp [rowSum, sum9, hfin]
  have hr2 : (if β 6 = b then n 6 else 0) + (if β 7 = b then n 7 else 0) + (if β 8 = b then n 8 else 0) =
      rowSum n β b 2 := by simp [rowSum, sum9, hfin]
  have hc0 : (if β 0 = b then n 0 else 0) + (if β 3 = b then n 3 else 0) + (if β 6 = b then n 6 else 0) =
      colSum n β b 0 := by simp [colSum, sum9, hfin]
  have hc1 : (if β 1 = b then n 1 else 0) + (if β 4 = b then n 4 else 0) + (if β 7 = b then n 7 else 0) =
      colSum n β b 1 := by simp [colSum, sum9, hfin]
  have hc2 : (if β 2 = b then n 2 else 0) + (if β 5 = b then n 5 else 0) + (if β 8 = b then n 8 else 0) =
      colSum n β b 2 := by simp [colSum, sum9, hfin]
  unfold addBlock
  simp only [hv, Nat.add_eq]
  rw [hr0, hr1, hr2, ← blockSize_eq_rows, brec_beq]
  by_cases hsz : blockSize n β b = 0
  · rw [ite_eq_left hsz]
    have hrz : rowSum n β b 0 = 0 ∧ rowSum n β b 1 = 0 ∧ rowSum n β b 2 = 0 := by
      have := blockSize_eq_rows n β b; omega
    have hcz : colSum n β b 0 = 0 ∧ colSum n β b 1 = 0 ∧ colSum n β b 2 = 0 := by
      have hbc : blockSize n β b = colSum n β b 0 + colSum n β b 1 + colSum n β b 2 := by
        simp only [blockSize, colSum, ← sum9_add]
        apply sum9_congr; intro t
        have ht : t.val % 3 = 0 ∨ t.val % 3 = 1 ∨ t.val % 3 = 2 := by omega
        rcases ht with h | h | h <;> by_cases hb : β t = b <;> simp [h, hb]
      omega
    have hbz : ∀ c, bal 0 (φ b) c = 0 := fun c => by simp [bal]
    simp only [hsz, hrz.1, hrz.2.1, hrz.2.2, hcz.1, hcz.2.1, hcz.2.2, hbz,
      lo3_zero, hi3_zero, w16, Nat.add_zero]
  · rw [ite_eq_right hsz, hc0, hc1, hc2,
      balF_eq _ _ 0 hφ, balF_eq _ _ 1 hφ, balF_eq _ _ 2 hφ]
    simp only [lo3F_eq, hi3F_eq, balVec]

/-- Soundness of the general 9-block coalescing checker `checkCoalU`. -/
theorem checkCoalU_sound {tree : KeyTree} (hv : tree.valid = true) {k : Nat} {n : Fin 9 → Nat}
    {code : Nat}
    (hok : checkCoalU tree k (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) code = true) :
    ∃ (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat),
      shapeOf (blockSize n β) ∈ tree.vals ∧
      FirstBands k n β (fun b => balVec (blockSize n β b) (φ b)) := by
  let l : Fin 9 → Fin 9 := fun t =>
    match t.val with
    | 0 => ⟨code % 9, Nat.mod_lt _ (by decide)⟩
    | 1 => ⟨(code / 9) % 9, Nat.mod_lt _ (by decide)⟩
    | 2 => ⟨(code / 9 / 9) % 9, Nat.mod_lt _ (by decide)⟩
    | 3 => ⟨(code / 9 / 9 / 9) % 9, Nat.mod_lt _ (by decide)⟩
    | 4 => ⟨(code / 9 / 9 / 9 / 9) % 9, Nat.mod_lt _ (by decide)⟩
    | 5 => ⟨(code / 9 / 9 / 9 / 9 / 9) % 9, Nat.mod_lt _ (by decide)⟩
    | 6 => ⟨(code / 9 / 9 / 9 / 9 / 9 / 9) % 9, Nat.mod_lt _ (by decide)⟩
    | 7 => ⟨(code / 9 / 9 / 9 / 9 / 9 / 9 / 9) % 9, Nat.mod_lt _ (by decide)⟩
    | _ => ⟨(code / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9) % 9, Nat.mod_lt _ (by decide)⟩
  let c9 := code / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9
  let φ : Fin 9 → Nat := fun b =>
    match b.val with
    | 0 => c9 % 3
    | 1 => (c9 / 3) % 3
    | 2 => (c9 / 3 / 3) % 3
    | 3 => (c9 / 3 / 3 / 3) % 3
    | 4 => (c9 / 3 / 3 / 3 / 3) % 3
    | 5 => (c9 / 3 / 3 / 3 / 3 / 3) % 3
    | 6 => (c9 / 3 / 3 / 3 / 3 / 3 / 3) % 3
    | 7 => (c9 / 3 / 3 / 3 / 3 / 3 / 3 / 3) % 3
    | _ => (c9 / 3 / 3 / 3 / 3 / 3 / 3 / 3 / 3) % 3
  have hφ : ∀ b : Fin 9, φ b < 3 := fun b => by
    rcases b with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | i, hi⟩
    all_goals first | (exact Nat.mod_lt _ (by decide)) | omega
  refine ⟨l, φ, ?_⟩
  unfold checkCoalU at hok
  simp only [nat_mod_eq, nat_div_eq] at hok
  have hl0 : code % 9 = (l 0).val := rfl
  have hl1 : code / 9 % 9 = (l 1).val := rfl
  have hl2 : code / 9 / 9 % 9 = (l 2).val := rfl
  have hl3 : code / 9 / 9 / 9 % 9 = (l 3).val := rfl
  have hl4 : code / 9 / 9 / 9 / 9 % 9 = (l 4).val := rfl
  have hl5 : code / 9 / 9 / 9 / 9 / 9 % 9 = (l 5).val := rfl
  have hl6 : code / 9 / 9 / 9 / 9 / 9 / 9 % 9 = (l 6).val := rfl
  have hl7 : code / 9 / 9 / 9 / 9 / 9 / 9 / 9 % 9 = (l 7).val := rfl
  have hl8 : code / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 % 9 = (l 8).val := rfl
  have hp0 : code / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 % 3 = φ 0 := rfl
  have hp1 : code / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 3 % 3 = φ 1 := rfl
  have hp2 : code / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 3 / 3 % 3 = φ 2 := rfl
  have hp3 : code / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 3 / 3 / 3 % 3 = φ 3 := rfl
  have hp4 : code / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 3 / 3 / 3 / 3 % 3 = φ 4 := rfl
  have hp5 : code / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 3 / 3 / 3 / 3 / 3 % 3 = φ 5 := rfl
  have hp6 : code / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 3 / 3 / 3 / 3 / 3 / 3 % 3 = φ 6 := rfl
  have hp7 : code / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 3 / 3 / 3 / 3 / 3 / 3 / 3 % 3 = φ 7 := rfl
  have hp8 : code / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 9 / 3 / 3 / 3 / 3 / 3 / 3 / 3 / 3 % 3 = φ 8 := rfl
  simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8,
    hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8] at hok
  have hs0 : ∀ k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont,
      addBlock 0 (l 0).val (l 1).val (l 2).val (l 3).val (l 4).val (l 5).val (l 6).val (l 7).val (l 8).val
        (φ 0) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8)
        k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont = _ := addBlock_eq n l φ 0 (hφ 0)
  have hs1 : ∀ k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont,
      addBlock 1 (l 0).val (l 1).val (l 2).val (l 3).val (l 4).val (l 5).val (l 6).val (l 7).val (l 8).val
        (φ 1) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8)
        k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont = _ := addBlock_eq n l φ 1 (hφ 1)
  have hs2 : ∀ k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont,
      addBlock 2 (l 0).val (l 1).val (l 2).val (l 3).val (l 4).val (l 5).val (l 6).val (l 7).val (l 8).val
        (φ 2) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8)
        k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont = _ := addBlock_eq n l φ 2 (hφ 2)
  have hs3 : ∀ k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont,
      addBlock 3 (l 0).val (l 1).val (l 2).val (l 3).val (l 4).val (l 5).val (l 6).val (l 7).val (l 8).val
        (φ 3) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8)
        k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont = _ := addBlock_eq n l φ 3 (hφ 3)
  have hs4 : ∀ k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont,
      addBlock 4 (l 0).val (l 1).val (l 2).val (l 3).val (l 4).val (l 5).val (l 6).val (l 7).val (l 8).val
        (φ 4) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8)
        k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont = _ := addBlock_eq n l φ 4 (hφ 4)
  have hs5 : ∀ k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont,
      addBlock 5 (l 0).val (l 1).val (l 2).val (l 3).val (l 4).val (l 5).val (l 6).val (l 7).val (l 8).val
        (φ 5) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8)
        k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont = _ := addBlock_eq n l φ 5 (hφ 5)
  have hs6 : ∀ k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont,
      addBlock 6 (l 0).val (l 1).val (l 2).val (l 3).val (l 4).val (l 5).val (l 6).val (l 7).val (l 8).val
        (φ 6) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8)
        k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont = _ := addBlock_eq n l φ 6 (hφ 6)
  have hs7 : ∀ k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont,
      addBlock 7 (l 0).val (l 1).val (l 2).val (l 3).val (l 4).val (l 5).val (l 6).val (l 7).val (l 8).val
        (φ 7) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8)
        k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont = _ := addBlock_eq n l φ 7 (hφ 7)
  have hs8 : ∀ k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont,
      addBlock 8 (l 0).val (l 1).val (l 2).val (l 3).val (l 4).val (l 5).val (l 6).val (l 7).val (l 8).val
        (φ 8) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8)
        k0 k1 k2 r0l r1l r2l r0h r1h r2h c0l c1l c2l c0h c1h c2h key cont = _ := addBlock_eq n l φ 8 (hφ 8)
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8] at hok
  simp only [Nat.zero_add, Bool.and_eq_true, Nat.ble_eq, Nat.sub_eq, Nat.add_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
    h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, hkey⟩ := hok
  have hsk : w16 (blockSize n l 0) + w16 (blockSize n l 1) + w16 (blockSize n l 2) +
      w16 (blockSize n l 3) + w16 (blockSize n l 4) + w16 (blockSize n l 5) +
      w16 (blockSize n l 6) + w16 (blockSize n l 7) + w16 (blockSize n l 8) =
      shapeKey (toList9 (blockSize n l)) := by
    simp only [shapeKey, toList9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rw [hsk] at hkey
  refine ⟨mem_vals_of_hasKey hv hkey, firstBands_of_bounds n l φ
    ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩ ⟨h7, h8⟩ ⟨h9, h10⟩ ⟨h11, h12⟩ ⟨h13, h14⟩ ⟨h15, h16⟩ ⟨h17, h18⟩⟩

/-! ### Fast 1-pair-merge coalescing checker (`checkMerge2`) -/

/-- Select entry `i` (`0 ≤ i ≤ 8`) from 9 values. -/
noncomputable def pick9 (n0 n1 n2 n3 n4 n5 n6 n7 n8 i : Nat) : Nat :=
  Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec
    n8 n7 (Nat.beq i 7)) n6 (Nat.beq i 6)) n5 (Nat.beq i 5)) n4 (Nat.beq i 4))
    n3 (Nat.beq i 3)) n2 (Nat.beq i 2)) n1 (Nat.beq i 1)) n0 (Nat.beq i 0)

theorem pick9_eq (f : Fin 9 → Nat) (i : Fin 9) :
    pick9 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) i.val = f i := by
  unfold pick9
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | x, hx⟩
  all_goals first | rfl | omega

/-- Fast coalescing checker for the dominant 1-pair-merge case (~88% of all profiles):
merges type `t2` into `t1` (`t1 ≠ t2`), keeping all other 7 types as singleton blocks.
`c` packs `t1` (mod 9), `t2` (mod 9), and 9 phases `p0..p8` (each mod 3). -/
noncomputable def checkMerge2 (tree : KeyTree) (k baseKey n0 n1 n2 n3 n4 n5 n6 n7 n8 c : Nat) : Bool :=
  let t1 := Nat.mod c 9; let c1 := Nat.div c 9
  let t2 := Nat.mod c1 9; let c2 := Nat.div c1 9
  Bool.rec (
    let p0 := Nat.mod c2 3; let d1 := Nat.div c2 3
    let p1 := Nat.mod d1 3; let d2 := Nat.div d1 3
    let p2 := Nat.mod d2 3; let d3 := Nat.div d2 3
    let p3 := Nat.mod d3 3; let d4 := Nat.div d3 3
    let p4 := Nat.mod d4 3; let d5 := Nat.div d4 3
    let p5 := Nat.mod d5 3; let d6 := Nat.div d5 3
    let p6 := Nat.mod d6 3; let d7 := Nat.div d6 3
    let p7 := Nat.mod d7 3; let p8 := Nat.mod (Nat.div d7 3) 3
    let a0 := Bool.rec (Bool.rec n0 0 (Nat.beq t2 0)) 0 (Nat.beq t1 0)
    let a1 := Bool.rec (Bool.rec n1 0 (Nat.beq t2 1)) 0 (Nat.beq t1 1)
    let a2 := Bool.rec (Bool.rec n2 0 (Nat.beq t2 2)) 0 (Nat.beq t1 2)
    let a3 := Bool.rec (Bool.rec n3 0 (Nat.beq t2 3)) 0 (Nat.beq t1 3)
    let a4 := Bool.rec (Bool.rec n4 0 (Nat.beq t2 4)) 0 (Nat.beq t1 4)
    let a5 := Bool.rec (Bool.rec n5 0 (Nat.beq t2 5)) 0 (Nat.beq t1 5)
    let a6 := Bool.rec (Bool.rec n6 0 (Nat.beq t2 6)) 0 (Nat.beq t1 6)
    let a7 := Bool.rec (Bool.rec n7 0 (Nat.beq t2 7)) 0 (Nat.beq t1 7)
    let a8 := Bool.rec (Bool.rec n8 0 (Nat.beq t2 8)) 0 (Nat.beq t1 8)
    let m00 := balF a0 p0 0; let m01 := balF a0 p0 1; let m02 := balF a0 p0 2
    let m10 := balF a1 p1 0; let m11 := balF a1 p1 1; let m12 := balF a1 p1 2
    let m20 := balF a2 p2 0; let m21 := balF a2 p2 1; let m22 := balF a2 p2 2
    let m30 := balF a3 p3 0; let m31 := balF a3 p3 1; let m32 := balF a3 p3 2
    let m40 := balF a4 p4 0; let m41 := balF a4 p4 1; let m42 := balF a4 p4 2
    let m50 := balF a5 p5 0; let m51 := balF a5 p5 1; let m52 := balF a5 p5 2
    let m60 := balF a6 p6 0; let m61 := balF a6 p6 1; let m62 := balF a6 p6 2
    let m70 := balF a7 p7 0; let m71 := balF a7 p7 1; let m72 := balF a7 p7 2
    let m80 := balF a8 p8 0; let m81 := balF a8 p8 1; let m82 := balF a8 p8 2
    let v1 := pick9 n0 n1 n2 n3 n4 n5 n6 n7 n8 t1
    let v2 := pick9 n0 n1 n2 n3 n4 n5 n6 n7 n8 t2
    let pm := pick9 p0 p1 p2 p3 p4 p5 p6 p7 p8 t1
    let sz := Nat.add v1 v2
    let mm0 := balF sz pm 0; let mm1 := balF sz pm 1; let mm2 := balF sz pm 2
    let r1 := Nat.div t1 3; let r2 := Nat.div t2 3
    let cl1 := Nat.mod t1 3; let cl2 := Nat.mod t2 3
    let hr0 := Nat.add (Bool.rec 0 v1 (Nat.beq r1 0)) (Bool.rec 0 v2 (Nat.beq r2 0))
    let hr1 := Nat.add (Bool.rec 0 v1 (Nat.beq r1 1)) (Bool.rec 0 v2 (Nat.beq r2 1))
    let hr2 := Nat.add (Bool.rec 0 v1 (Nat.beq r1 2)) (Bool.rec 0 v2 (Nat.beq r2 2))
    let hc0 := Nat.add (Bool.rec 0 v1 (Nat.beq cl1 0)) (Bool.rec 0 v2 (Nat.beq cl2 0))
    let hc1 := Nat.add (Bool.rec 0 v1 (Nat.beq cl1 1)) (Bool.rec 0 v2 (Nat.beq cl2 1))
    let hc2 := Nat.add (Bool.rec 0 v1 (Nat.beq cl1 2)) (Bool.rec 0 v2 (Nat.beq cl2 2))
    let k0 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add m00 m10) m20) m30) m40) m50) m60) m70) m80) mm0
    let k1 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add m01 m11) m21) m31) m41) m51) m61) m71) m81) mm1
    let k2 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add m02 m12) m22) m32) m42) m52) m62) m72) m82) mm2
    let br0 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add m00 m10) m20) m31) m41) m51) m62) m72) m82
    let br1 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add m01 m11) m21) m32) m42) m52) m60) m70) m80
    let br2 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add m02 m12) m22) m30) m40) m50) m61) m71) m81
    let bc0 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add m00 m30) m60) m11) m41) m71) m22) m52) m82
    let bc1 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add m01 m31) m61) m12) m42) m72) m20) m50) m80
    let bc2 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add m02 m32) m62) m10) m40) m70) m21) m51) m81
    let key := Nat.sub (Nat.sub (Nat.add baseKey (w16 sz)) (w16 v1)) (w16 v2)
    let km1 := Nat.sub k 1
    let km2 := Nat.sub k 2
    let kp1 := Nat.add k 1
    let kp2 := Nat.add k 2
    let kp3 := Nat.add k 3
    Nat.ble k k0 && Nat.ble k0 kp1 &&
    Nat.ble k k1 && Nat.ble k1 kp1 &&
    Nat.ble k k2 && Nat.ble k2 kp1 &&
    Nat.ble km1 (Nat.add br0 (lo3F hr0 hr1 hr2 mm0 mm1 mm2 sz)) &&
    Nat.ble (Nat.add br0 (hi3F hr0 hr1 hr2 mm0 mm1 mm2)) kp2 &&
    Nat.ble km1 (Nat.add br1 (lo3F hr2 hr0 hr1 mm0 mm1 mm2 sz)) &&
    Nat.ble (Nat.add br1 (hi3F hr2 hr0 hr1 mm0 mm1 mm2)) kp2 &&
    Nat.ble km1 (Nat.add br2 (lo3F hr1 hr2 hr0 mm0 mm1 mm2 sz)) &&
    Nat.ble (Nat.add br2 (hi3F hr1 hr2 hr0 mm0 mm1 mm2)) kp2 &&
    Nat.ble km2 (Nat.add bc0 (lo3F hc0 hc1 hc2 mm0 mm1 mm2 sz)) &&
    Nat.ble (Nat.add bc0 (hi3F hc0 hc1 hc2 mm0 mm1 mm2)) kp3 &&
    Nat.ble km2 (Nat.add bc1 (lo3F hc2 hc0 hc1 mm0 mm1 mm2 sz)) &&
    Nat.ble (Nat.add bc1 (hi3F hc2 hc0 hc1 mm0 mm1 mm2)) kp3 &&
    Nat.ble km2 (Nat.add bc2 (lo3F hc1 hc2 hc0 mm0 mm1 mm2 sz)) &&
    Nat.ble (Nat.add bc2 (hi3F hc1 hc2 hc0 mm0 mm1 mm2)) kp3 &&
    tree.hasKey key
  ) false (Nat.beq t1 t2)

theorem sum9_split_pair (f : Fin 9 → Nat) (t1 t2 : Fin 9) (hne : t1 ≠ t2) :
    sum9 f = sum9 (fun b => if b = t1 ∨ b = t2 then 0 else f b) + f t1 + f t2 := by
  have e : ∀ b : Fin 9, f b = (if b = t1 ∨ b = t2 then 0 else f b) +
      (if t1 = b then f b else 0) + (if t2 = b then f b else 0) := fun b => by
    by_cases h1 : b = t1
    · subst h1; simp [hne.symm]
    · by_cases h2 : b = t2
      · subst h2; simp [hne]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  rw [sum9_congr e, sum9_add, sum9_add, sum9_single, sum9_single]

/-- Soundness of the fast 1-pair-merge checker `checkMerge2`. -/
theorem checkMerge2_sound {tree : KeyTree} (hv : tree.valid = true) {k baseKey : Nat}
    {n : Fin 9 → Nat} {c : Nat}
    (hbase : baseKey = shapeKey (toList9 n))
    (hok : checkMerge2 tree k baseKey (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) c = true) :
    ∃ (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat),
      shapeOf (blockSize n β) ∈ tree.vals ∧
      FirstBands k n β (fun b => balVec (blockSize n β b) (φ b)) := by
  unfold checkMerge2 at hok
  rw [brec_beq] at hok
  by_cases heqt : Nat.mod c 9 = Nat.mod (Nat.div c 9) 9
  · rw [ite_eq_left heqt] at hok; cases hok
  rw [ite_eq_right heqt] at hok
  let t1 : Fin 9 := ⟨c % 9, Nat.mod_lt _ (by decide)⟩
  let t2 : Fin 9 := ⟨(c / 9) % 9, Nat.mod_lt _ (by decide)⟩
  have hne : t1 ≠ t2 := fun e => heqt (congrArg Fin.val e)
  let c2 := c / 9 / 9
  let φ : Fin 9 → Nat := fun b =>
    match b.val with
    | 0 => c2 % 3
    | 1 => (c2 / 3) % 3
    | 2 => (c2 / 3 / 3) % 3
    | 3 => (c2 / 3 / 3 / 3) % 3
    | 4 => (c2 / 3 / 3 / 3 / 3) % 3
    | 5 => (c2 / 3 / 3 / 3 / 3 / 3) % 3
    | 6 => (c2 / 3 / 3 / 3 / 3 / 3 / 3) % 3
    | 7 => (c2 / 3 / 3 / 3 / 3 / 3 / 3 / 3) % 3
    | _ => (c2 / 3 / 3 / 3 / 3 / 3 / 3 / 3 / 3) % 3
  have hφ : ∀ b : Fin 9, φ b < 3 := fun b => by
    rcases b with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | i, hi⟩
    all_goals first | (exact Nat.mod_lt _ (by decide)) | omega
  let β : Fin 9 → Fin 9 := fun t => if t = t2 then t1 else t
  refine ⟨β, φ, ?_⟩
  -- Compute `blockSize`, `rowSum`, `colSum` of `β` at every block `b`
  have hbsz_t2 : blockSize n β t2 = 0 := by
    unfold blockSize
    have hz : ∀ t : Fin 9, (if β t = t2 then n t else 0) = 0 := fun t => by
      simp only [β]
      by_cases ht : t = t2
      · simp [ht, hne]
      · simp [ht]
    rw [sum9_congr hz]; rfl
  have hbsz_t1 : blockSize n β t1 = n t1 + n t2 := by
    unfold blockSize
    have he : ∀ t : Fin 9, (if β t = t1 then n t else 0) =
        (if t1 = t then n t else 0) + (if t2 = t then n t else 0) := fun t => by
      simp only [β]
      by_cases h2 : t = t2
      · subst h2; simp [hne]
      · by_cases h1 : t = t1
        · subst h1; simp [hne, hne.symm]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [sum9_congr he, sum9_add, sum9_single, sum9_single]
  have hbsz_other : ∀ b : Fin 9, b ≠ t1 → b ≠ t2 → blockSize n β b = n b := fun b hb1 hb2 => by
    unfold blockSize
    have he : ∀ t : Fin 9, (if β t = b then n t else 0) = if b = t then n t else 0 := fun t => by
      simp only [β]
      by_cases h2 : t = t2
      · subst h2; simp [hb1.symm, hb2]
      · by_cases hb : t = b
        · subst hb; simp [h2]
        · simp [h2, hb, Ne.symm hb]
    rw [sum9_congr he, sum9_single]
  have hrow_t1 : ∀ r, rowSum n β t1 r =
      (if t1.val / 3 = r then n t1 else 0) + (if t2.val / 3 = r then n t2 else 0) := fun r => by
    unfold rowSum
    have he : ∀ t : Fin 9, (if β t = t1 ∧ t.val / 3 = r then n t else 0) =
        (if t1 = t then (if t.val / 3 = r then n t else 0) else 0) +
        (if t2 = t then (if t.val / 3 = r then n t else 0) else 0) := fun t => by
      simp only [β]
      by_cases h2 : t = t2
      · subst h2; simp [hne]
      · by_cases h1 : t = t1
        · subst h1; simp [hne, hne.symm]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [sum9_congr he, sum9_add, sum9_single, sum9_single]
  have hcol_t1 : ∀ col, colSum n β t1 col =
      (if t1.val % 3 = col then n t1 else 0) + (if t2.val % 3 = col then n t2 else 0) := fun col => by
    unfold colSum
    have he : ∀ t : Fin 9, (if β t = t1 ∧ t.val % 3 = col then n t else 0) =
        (if t1 = t then (if t.val % 3 = col then n t else 0) else 0) +
        (if t2 = t then (if t.val % 3 = col then n t else 0) else 0) := fun t => by
      simp only [β]
      by_cases h2 : t = t2
      · subst h2; simp [hne]
      · by_cases h1 : t = t1
        · subst h1; simp [hne, hne.symm]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [sum9_congr he, sum9_add, sum9_single, sum9_single]
  have hrow_t2 : ∀ r, rowSum n β t2 r = 0 := fun r => by
    have := blockSize_eq_rows n β t2; rw [hbsz_t2] at this
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with rfl | rfl | rfl | hr
    · omega
    · omega
    · omega
    · unfold rowSum
      have hz : ∀ t : Fin 9, (if β t = t2 ∧ t.val / 3 = r then n t else 0) = 0 := fun t => by
        have : t.val / 3 < 3 := by omega
        simp [show t.val / 3 ≠ r by omega]
      rw [sum9_congr hz]; rfl
  have hcol_t2 : ∀ col, colSum n β t2 col = 0 := fun col => by
    unfold colSum
    have hz : ∀ t : Fin 9, (if β t = t2 ∧ t.val % 3 = col then n t else 0) = 0 := fun t => by
      simp only [β]; by_cases h : t = t2 <;> simp [h, hne]
    rw [sum9_congr hz]; rfl
  have hrow_other : ∀ b : Fin 9, b ≠ t1 → b ≠ t2 → ∀ r,
      rowSum n β b r = if b.val / 3 = r then n b else 0 := fun b hb1 hb2 r => by
    unfold rowSum
    have he : ∀ t : Fin 9, (if β t = b ∧ t.val / 3 = r then n t else 0) =
        if b = t then (if t.val / 3 = r then n t else 0) else 0 := fun t => by
      simp only [β]
      by_cases h2 : t = t2
      · subst h2; simp [hb1.symm, hb2]
      · by_cases hb : t = b
        · subst hb; simp [h2]
        · simp [h2, hb, Ne.symm hb]
    rw [sum9_congr he, sum9_single]
  have hcol_other : ∀ b : Fin 9, b ≠ t1 → b ≠ t2 → ∀ col,
      colSum n β b col = if b.val % 3 = col then n b else 0 := fun b hb1 hb2 col => by
    unfold colSum
    have he : ∀ t : Fin 9, (if β t = b ∧ t.val % 3 = col then n t else 0) =
        if b = t then (if t.val % 3 = col then n t else 0) else 0 := fun t => by
      simp only [β]
      by_cases h2 : t = t2
      · subst h2; simp [hb1.symm, hb2]
      · by_cases hb : t = b
        · subst hb; simp [h2]
        · simp [h2, hb, Ne.symm hb]
    rw [sum9_congr he, sum9_single]
  -- Define masked singletons `a b = if b = t1 ∨ b = t2 then 0 else n b`
  let a : Fin 9 → Nat := fun b => if b = t1 ∨ b = t2 then 0 else n b
  have ha_eq : ∀ b : Fin 9,
      (Bool.rec (Bool.rec (n b) 0 (Nat.beq t2.val b.val)) 0 (Nat.beq t1.val b.val) : Nat) = a b := fun b => by
    rw [brec_beq, brec_beq]; simp only [a, Fin.ext_iff]
    by_cases h1 : b.val = t1.val
    · simp [h1]
    · by_cases h2 : b.val = t2.val
      · simp [h2]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  -- Simplify `hok` by replacing all `a_i`, `balF`, `pick9`, `hr`, `hc`, `lo3F`, `hi3F`
  have hbal_zero : ∀ p c, bal 0 p c = 0 := fun p c => by simp [bal]
  have hp_pick : pick9 (φ 0) (φ 1) (φ 2) (φ 3) (φ 4) (φ 5) (φ 6) (φ 7) (φ 8) t1.val = φ t1 :=
    pick9_eq φ t1
  have hn1_pick : pick9 (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) t1.val = n t1 :=
    pick9_eq n t1
  have hn2_pick : pick9 (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) t2.val = n t2 :=
    pick9_eq n t2
  -- Extract the 19 conjuncts from `hok`
  have ht1v : c % 9 = t1.val := rfl
  have ht2v : c / 9 % 9 = t2.val := rfl
  have hp0 : c / 9 / 9 % 3 = φ 0 := rfl
  have hp1 : c / 9 / 9 / 3 % 3 = φ 1 := rfl
  have hp2 : c / 9 / 9 / 3 / 3 % 3 = φ 2 := rfl
  have hp3 : c / 9 / 9 / 3 / 3 / 3 % 3 = φ 3 := rfl
  have hp4 : c / 9 / 9 / 3 / 3 / 3 / 3 % 3 = φ 4 := rfl
  have hp5 : c / 9 / 9 / 3 / 3 / 3 / 3 / 3 % 3 = φ 5 := rfl
  have hp6 : c / 9 / 9 / 3 / 3 / 3 / 3 / 3 / 3 % 3 = φ 6 := rfl
  have hp7 : c / 9 / 9 / 3 / 3 / 3 / 3 / 3 / 3 / 3 % 3 = φ 7 := rfl
  have hp8 : c / 9 / 9 / 3 / 3 / 3 / 3 / 3 / 3 / 3 / 3 % 3 = φ 8 := rfl
  simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq, nat_mod_eq,
    ht1v, ht2v, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8] at hok
  have ha_if : ∀ b : Fin 9, (if t1.val = b.val then 0 else if t2.val = b.val then 0 else n b) = a b := fun b => by
    have h := ha_eq b; rw [brec_beq, brec_beq] at h; exact h
  have ha0 : (if t1.val = 0 then 0 else if t2.val = 0 then 0 else n 0) = a 0 := ha_if 0
  have ha1 : (if t1.val = 1 then 0 else if t2.val = 1 then 0 else n 1) = a 1 := ha_if 1
  have ha2 : (if t1.val = 2 then 0 else if t2.val = 2 then 0 else n 2) = a 2 := ha_if 2
  have ha3 : (if t1.val = 3 then 0 else if t2.val = 3 then 0 else n 3) = a 3 := ha_if 3
  have ha4 : (if t1.val = 4 then 0 else if t2.val = 4 then 0 else n 4) = a 4 := ha_if 4
  have ha5 : (if t1.val = 5 then 0 else if t2.val = 5 then 0 else n 5) = a 5 := ha_if 5
  have ha6 : (if t1.val = 6 then 0 else if t2.val = 6 then 0 else n 6) = a 6 := ha_if 6
  have ha7 : (if t1.val = 7 then 0 else if t2.val = 7 then 0 else n 7) = a 7 := ha_if 7
  have ha8 : (if t1.val = 8 then 0 else if t2.val = 8 then 0 else n 8) = a 8 := ha_if 8
  simp only [brec_beq, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8,
    hp_pick, hn1_pick, hn2_pick, balF_eq _ _ _ (hφ _),
    lo3F_eq, hi3F_eq, Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
    h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, hkey⟩ := hok
  -- 1. Key identity: `baseKey + w16 (n t1 + n t2) - w16 (n t1) - w16 (n t2) = shapeKey (toList9 (blockSize n β))`
  have hkey_eq : baseKey + w16 (n t1 + n t2) - w16 (n t1) - w16 (n t2) =
      shapeKey (toList9 (blockSize n β)) := by
    have hsk_n : shapeKey (toList9 n) = sum9 (fun b => w16 (n b)) := by
      simp only [shapeKey, toList9, sum9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    have hsk_b : shapeKey (toList9 (blockSize n β)) = sum9 (fun b => w16 (blockSize n β b)) := by
      simp only [shapeKey, toList9, sum9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    rw [hbase, hsk_n, hsk_b, sum9_split_pair (fun b => w16 (n b)) t1 t2 hne,
      sum9_split_pair (fun b => w16 (blockSize n β b)) t1 t2 hne, hbsz_t1, hbsz_t2, w16]
    have hrest : sum9 (fun b => if b = t1 ∨ b = t2 then 0 else w16 (n b)) =
        sum9 (fun b => if b = t1 ∨ b = t2 then 0 else w16 (blockSize n β b)) := by
      apply sum9_congr; intro b
      by_cases hb : b = t1 ∨ b = t2
      · simp [hb]
      · have ⟨hb1, hb2⟩ : b ≠ t1 ∧ b ≠ t2 := not_or.mp hb
        simp [hb1, hb2, hbsz_other b hb1 hb2]
    rw [hrest]; omega
  rw [hkey_eq] at hkey
  -- 2. Sum identities for `k0, k1, k2`
  have hk_sum : ∀ d,
      bal (a 0) (φ 0) d + bal (a 1) (φ 1) d + bal (a 2) (φ 2) d +
      bal (a 3) (φ 3) d + bal (a 4) (φ 4) d + bal (a 5) (φ 5) d +
      bal (a 6) (φ 6) d + bal (a 7) (φ 7) d + bal (a 8) (φ 8) d +
      bal (n t1 + n t2) (φ t1) d =
      sum9 (fun b => bal (blockSize n β b) (φ b) d) := fun d => by
    rw [sum9_split_pair (fun b => bal (blockSize n β b) (φ b) d) t1 t2 hne,
      hbsz_t1, hbsz_t2, hbal_zero, Nat.add_zero]
    have hrest : sum9 (fun b => bal (a b) (φ b) d) =
        sum9 (fun b => if b = t1 ∨ b = t2 then 0 else bal (blockSize n β b) (φ b) d) := by
      apply sum9_congr; intro b
      by_cases hb : b = t1 ∨ b = t2
      · simp [a, hb, hbal_zero]
      · have ⟨hb1, hb2⟩ : b ≠ t1 ∧ b ≠ t2 := not_or.mp hb
        simp [a, hb1, hb2, hbsz_other b hb1 hb2]
    simpa only [sum9] using congrArg (· + bal (n t1 + n t2) (φ t1) d) hrest
  -- 3. Sum identities for row/col lo and hi
  have hsing : ∀ (b : Fin 9) (idx sh : Nat) (hidx : idx < 3) (hsh : sh < 3)
      (f : Nat → Nat), (∀ r, f r = if idx = r then n b else 0) → b ≠ t1 → b ≠ t2 →
      lo3 (f ((3 - sh) % 3), f ((4 - sh) % 3), f ((5 - sh) % 3))
          (balVec (blockSize n β b) (φ b)) (blockSize n β b) =
        bal (a b) (φ b) ((idx + sh) % 3) ∧
      hi3 (f ((3 - sh) % 3), f ((4 - sh) % 3), f ((5 - sh) % 3))
          (balVec (blockSize n β b) (φ b)) =
        bal (a b) (φ b) ((idx + sh) % 3) := by
    intro b idx sh hidx hsh f hf hb1 hb2
    have hab : a b = n b := by simp [a, hb1, hb2]
    rw [hbsz_other b hb1 hb2, hab, hf, hf, hf]
    rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show sh = 0 ∨ sh = 1 ∨ sh = 2 by omega) with rfl | rfl | rfl <;>
      simp [lo3_pure0, lo3_pure1, lo3_pure2, hi3_pure0, hi3_pure1, hi3_pure2]
  have hrow_sum : ∀ sh : Nat, sh < 3 →
      sum9 (fun b => bal (a b) (φ b) ((b.val / 3 + sh) % 3)) +
        lo3 (rowSum n β t1 ((3 - sh) % 3), rowSum n β t1 ((4 - sh) % 3), rowSum n β t1 ((5 - sh) % 3))
            (balVec (n t1 + n t2) (φ t1)) (n t1 + n t2) =
        sum9 (fun b => lo3 (rowSum n β b ((3 - sh) % 3), rowSum n β b ((4 - sh) % 3), rowSum n β b ((5 - sh) % 3))
            (balVec (blockSize n β b) (φ b)) (blockSize n β b)) ∧
      sum9 (fun b => bal (a b) (φ b) ((b.val / 3 + sh) % 3)) +
        hi3 (rowSum n β t1 ((3 - sh) % 3), rowSum n β t1 ((4 - sh) % 3), rowSum n β t1 ((5 - sh) % 3))
            (balVec (n t1 + n t2) (φ t1)) =
        sum9 (fun b => hi3 (rowSum n β b ((3 - sh) % 3), rowSum n β b ((4 - sh) % 3), rowSum n β b ((5 - sh) % 3))
            (balVec (blockSize n β b) (φ b))) := by
    intro sh hsh
    constructor
    · conv => rhs; rw [sum9_split_pair _ t1 t2 hne, hbsz_t1, hbsz_t2, hrow_t2, hrow_t2, hrow_t2, lo3_zero, Nat.add_zero]
      congr 1; apply sum9_congr; intro b
      by_cases hb : b = t1 ∨ b = t2
      · simp [a, hb, hbal_zero]
      · have ⟨hb1, hb2⟩ : b ≠ t1 ∧ b ≠ t2 := not_or.mp hb
        simp only [hb1, hb2, or_self, ↓reduceIte]
        exact (hsing b (b.val / 3) sh (by omega) hsh (rowSum n β b) (hrow_other b hb1 hb2) hb1 hb2).1.symm
    · conv => rhs; rw [sum9_split_pair _ t1 t2 hne, hbsz_t1, hbsz_t2, hrow_t2, hrow_t2, hrow_t2, hi3_zero, Nat.add_zero]
      congr 1; apply sum9_congr; intro b
      by_cases hb : b = t1 ∨ b = t2
      · simp [a, hb, hbal_zero]
      · have ⟨hb1, hb2⟩ : b ≠ t1 ∧ b ≠ t2 := not_or.mp hb
        simp only [hb1, hb2, or_self, ↓reduceIte]
        exact (hsing b (b.val / 3) sh (by omega) hsh (rowSum n β b) (hrow_other b hb1 hb2) hb1 hb2).2.symm
  have hcol_sum : ∀ sh : Nat, sh < 3 →
      sum9 (fun b => bal (a b) (φ b) ((b.val % 3 + sh) % 3)) +
        lo3 (colSum n β t1 ((3 - sh) % 3), colSum n β t1 ((4 - sh) % 3), colSum n β t1 ((5 - sh) % 3))
            (balVec (n t1 + n t2) (φ t1)) (n t1 + n t2) =
        sum9 (fun b => lo3 (colSum n β b ((3 - sh) % 3), colSum n β b ((4 - sh) % 3), colSum n β b ((5 - sh) % 3))
            (balVec (blockSize n β b) (φ b)) (blockSize n β b)) ∧
      sum9 (fun b => bal (a b) (φ b) ((b.val % 3 + sh) % 3)) +
        hi3 (colSum n β t1 ((3 - sh) % 3), colSum n β t1 ((4 - sh) % 3), colSum n β t1 ((5 - sh) % 3))
            (balVec (n t1 + n t2) (φ t1)) =
        sum9 (fun b => hi3 (colSum n β b ((3 - sh) % 3), colSum n β b ((4 - sh) % 3), colSum n β b ((5 - sh) % 3))
            (balVec (blockSize n β b) (φ b))) := by
    intro sh hsh
    constructor
    · conv => rhs; rw [sum9_split_pair _ t1 t2 hne, hbsz_t1, hbsz_t2, hcol_t2, hcol_t2, hcol_t2, lo3_zero, Nat.add_zero]
      congr 1; apply sum9_congr; intro b
      by_cases hb : b = t1 ∨ b = t2
      · simp [a, hb, hbal_zero]
      · have ⟨hb1, hb2⟩ : b ≠ t1 ∧ b ≠ t2 := not_or.mp hb
        simp only [hb1, hb2, or_self, ↓reduceIte]
        exact (hsing b (b.val % 3) sh (by omega) hsh (colSum n β b) (hcol_other b hb1 hb2) hb1 hb2).1.symm
    · conv => rhs; rw [sum9_split_pair _ t1 t2 hne, hbsz_t1, hbsz_t2, hcol_t2, hcol_t2, hcol_t2, hi3_zero, Nat.add_zero]
      congr 1; apply sum9_congr; intro b
      by_cases hb : b = t1 ∨ b = t2
      · simp [a, hb, hbal_zero]
      · have ⟨hb1, hb2⟩ : b ≠ t1 ∧ b ≠ t2 := not_or.mp hb
        simp only [hb1, hb2, or_self, ↓reduceIte]
        exact (hsing b (b.val % 3) sh (by omega) hsh (colSum n β b) (hcol_other b hb1 hb2) hb1 hb2).2.symm
  -- Rewrite the 18 inequalities in `h1..h18` into `firstBands_of_bounds`
  have hbr0 : bal (a 0) (φ 0) 0 + bal (a 1) (φ 1) 0 + bal (a 2) (φ 2) 0 +
      bal (a 3) (φ 3) 1 + bal (a 4) (φ 4) 1 + bal (a 5) (φ 5) 1 +
      bal (a 6) (φ 6) 2 + bal (a 7) (φ 7) 2 + bal (a 8) (φ 8) 2 =
      sum9 (fun b => bal (a b) (φ b) ((b.val / 3 + 0) % 3)) := rfl
  have hbr1 : bal (a 0) (φ 0) 1 + bal (a 1) (φ 1) 1 + bal (a 2) (φ 2) 1 +
      bal (a 3) (φ 3) 2 + bal (a 4) (φ 4) 2 + bal (a 5) (φ 5) 2 +
      bal (a 6) (φ 6) 0 + bal (a 7) (φ 7) 0 + bal (a 8) (φ 8) 0 =
      sum9 (fun b => bal (a b) (φ b) ((b.val / 3 + 1) % 3)) := rfl
  have hbr2 : bal (a 0) (φ 0) 2 + bal (a 1) (φ 1) 2 + bal (a 2) (φ 2) 2 +
      bal (a 3) (φ 3) 0 + bal (a 4) (φ 4) 0 + bal (a 5) (φ 5) 0 +
      bal (a 6) (φ 6) 1 + bal (a 7) (φ 7) 1 + bal (a 8) (φ 8) 1 =
      sum9 (fun b => bal (a b) (φ b) ((b.val / 3 + 2) % 3)) := rfl
  have hbc0 : bal (a 0) (φ 0) 0 + bal (a 3) (φ 3) 0 + bal (a 6) (φ 6) 0 +
      bal (a 1) (φ 1) 1 + bal (a 4) (φ 4) 1 + bal (a 7) (φ 7) 1 +
      bal (a 2) (φ 2) 2 + bal (a 5) (φ 5) 2 + bal (a 8) (φ 8) 2 =
      sum9 (fun b => bal (a b) (φ b) ((b.val % 3 + 0) % 3)) := by
    show _ = bal (a 0) (φ 0) 0 + bal (a 1) (φ 1) 1 + bal (a 2) (φ 2) 2 +
      bal (a 3) (φ 3) 0 + bal (a 4) (φ 4) 1 + bal (a 5) (φ 5) 2 +
      bal (a 6) (φ 6) 0 + bal (a 7) (φ 7) 1 + bal (a 8) (φ 8) 2
    omega
  have hbc1 : bal (a 0) (φ 0) 1 + bal (a 3) (φ 3) 1 + bal (a 6) (φ 6) 1 +
      bal (a 1) (φ 1) 2 + bal (a 4) (φ 4) 2 + bal (a 7) (φ 7) 2 +
      bal (a 2) (φ 2) 0 + bal (a 5) (φ 5) 0 + bal (a 8) (φ 8) 0 =
      sum9 (fun b => bal (a b) (φ b) ((b.val % 3 + 1) % 3)) := by
    show _ = bal (a 0) (φ 0) 1 + bal (a 1) (φ 1) 2 + bal (a 2) (φ 2) 0 +
      bal (a 3) (φ 3) 1 + bal (a 4) (φ 4) 2 + bal (a 5) (φ 5) 0 +
      bal (a 6) (φ 6) 1 + bal (a 7) (φ 7) 2 + bal (a 8) (φ 8) 0
    omega
  have hbc2 : bal (a 0) (φ 0) 2 + bal (a 3) (φ 3) 2 + bal (a 6) (φ 6) 2 +
      bal (a 1) (φ 1) 0 + bal (a 4) (φ 4) 0 + bal (a 7) (φ 7) 0 +
      bal (a 2) (φ 2) 1 + bal (a 5) (φ 5) 1 + bal (a 8) (φ 8) 1 =
      sum9 (fun b => bal (a b) (φ b) ((b.val % 3 + 2) % 3)) := by
    show _ = bal (a 0) (φ 0) 2 + bal (a 1) (φ 1) 0 + bal (a 2) (φ 2) 1 +
      bal (a 3) (φ 3) 2 + bal (a 4) (φ 4) 0 + bal (a 5) (φ 5) 1 +
      bal (a 6) (φ 6) 2 + bal (a 7) (φ 7) 0 + bal (a 8) (φ 8) 1
    omega
  have hhr0 : (if t1.val / 3 = 0 then n t1 else 0) + (if t2.val / 3 = 0 then n t2 else 0) = rowSum n β t1 0 :=
    (hrow_t1 0).symm
  have hhr1 : (if t1.val / 3 = 1 then n t1 else 0) + (if t2.val / 3 = 1 then n t2 else 0) = rowSum n β t1 1 :=
    (hrow_t1 1).symm
  have hhr2 : (if t1.val / 3 = 2 then n t1 else 0) + (if t2.val / 3 = 2 then n t2 else 0) = rowSum n β t1 2 :=
    (hrow_t1 2).symm
  have hhc0 : (if t1.val % 3 = 0 then n t1 else 0) + (if t2.val % 3 = 0 then n t2 else 0) = colSum n β t1 0 :=
    (hcol_t1 0).symm
  have hhc1 : (if t1.val % 3 = 1 then n t1 else 0) + (if t2.val % 3 = 1 then n t2 else 0) = colSum n β t1 1 :=
    (hcol_t1 1).symm
  have hhc2 : (if t1.val % 3 = 2 then n t1 else 0) + (if t2.val % 3 = 2 then n t2 else 0) = colSum n β t1 2 :=
    (hcol_t1 2).symm
  have hbv : (bal (n t1 + n t2) (φ t1) 0, bal (n t1 + n t2) (φ t1) 1, bal (n t1 + n t2) (φ t1) 2) =
      balVec (n t1 + n t2) (φ t1) := rfl
  rw [hk_sum 0] at h1 h2
  rw [hk_sum 1] at h3 h4
  rw [hk_sum 2] at h5 h6
  rw [hbr0, hhr0, hhr1, hhr2, hbv] at h7 h8
  rw [hbr1, hhr0, hhr1, hhr2, hbv] at h9 h10
  rw [hbr2, hhr0, hhr1, hhr2, hbv] at h11 h12
  rw [hbc0, hhc0, hhc1, hhc2, hbv] at h13 h14
  rw [hbc1, hhc0, hhc1, hhc2, hbv] at h15 h16
  rw [hbc2, hhc0, hhc1, hhc2, hbv] at h17 h18
  rw [(hrow_sum 0 (by decide)).1] at h7
  rw [(hrow_sum 0 (by decide)).2] at h8
  rw [(hrow_sum 1 (by decide)).1] at h9
  rw [(hrow_sum 1 (by decide)).2] at h10
  rw [(hrow_sum 2 (by decide)).1] at h11
  rw [(hrow_sum 2 (by decide)).2] at h12
  rw [(hcol_sum 0 (by decide)).1] at h13
  rw [(hcol_sum 0 (by decide)).2] at h14
  rw [(hcol_sum 1 (by decide)).1] at h15
  rw [(hcol_sum 1 (by decide)).2] at h16
  rw [(hcol_sum 2 (by decide)).1] at h17
  rw [(hcol_sum 2 (by decide)).2] at h18
  exact ⟨mem_vals_of_hasKey hv hkey, firstBands_of_bounds n β φ
    ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩ ⟨h7, h8⟩ ⟨h9, h10⟩ ⟨h11, h12⟩ ⟨h13, h14⟩ ⟨h15, h16⟩ ⟨h17, h18⟩⟩

/-! ## Combined leaf check and bad-shape multiset-permutation walker -/

/-- A profile `n` is covered by `goodShapes` and `res` if it either coalesces into a shape in
`goodShapes` with `FirstBands k`, or appears explicitly in `res`. -/
def ProfileCovered (k : Nat) (goodShapes res : List (List Nat)) (n : Fin 9 → Nat) : Prop :=
  (∃ (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat),
    shapeOf (blockSize n β) ∈ goodShapes ∧
    FirstBands k n β (fun b => balVec (blockSize n β b) (φ b))) ∨
  toList9 n ∈ res

/-- Combined certificate leaf check:
* `code = 0` → explicit residual list `res`;
* `code = 2 * c + 1` → fast 1-pair-merge `checkMerge2`;
* `code = 2 * c + 2` → general 9-block `checkCoalU`. -/
noncomputable def leafOK (tree : KeyTree) (res : List (List Nat)) (k baseKey : Nat)
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 code : Nat) : Bool :=
  Bool.rec
    (Bool.rec
      (checkCoalU tree k n0 n1 n2 n3 n4 n5 n6 n7 n8 (Nat.sub (Nat.div code 2) 1))
      (checkMerge2 tree k baseKey n0 n1 n2 n3 n4 n5 n6 n7 n8 (Nat.div code 2))
      (Nat.beq (Nat.mod code 2) 1))
    (res.contains [n0, n1, n2, n3, n4, n5, n6, n7, n8])
    (Nat.beq code 0)

theorem leafOK_sound {tree : KeyTree} (hv : tree.valid = true) {res : List (List Nat)}
    {k baseKey : Nat} {n : Fin 9 → Nat} {code : Nat}
    (hbase : baseKey = shapeKey (toList9 n))
    (hok : leafOK tree res k baseKey (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) code = true) :
    ProfileCovered k tree.vals res n := by
  unfold leafOK at hok
  rw [brec_beq] at hok
  by_cases hc0 : code = 0
  · rw [ite_eq_left hc0] at hok
    exact Or.inr (List.elem_iff.mp hok)
  · rw [ite_eq_right hc0, brec_beq] at hok
    simp only [nat_mod_eq, nat_div_eq, Nat.sub_eq] at hok
    by_cases hodd : code % 2 = 1
    · rw [ite_eq_left hodd] at hok
      exact Or.inl (checkMerge2_sound hv hbase hok)
    · rw [ite_eq_right hodd] at hok
      exact Or.inl (checkCoalU_sound hv hok)

/-- Expand a `(value, count)` multiset into a flat list. -/
def expandMS : List (Nat × Nat) → List Nat
  | [] => []
  | (v, c) :: rest => List.replicate c v ++ expandMS rest

/-- All distinct `(v, rem')` choices obtained by decrementing one positive multiplicity in `rem`. -/
def picksAux : List (Nat × Nat) → List (Nat × Nat) → List (Nat × List (Nat × Nat))
  | _, [] => []
  | pre, (v, 0) :: rest => picksAux (pre ++ [(v, 0)]) rest
  | pre, (v, c + 1) :: rest =>
      let rem' := if c = 0 then pre ++ rest else pre ++ (v, c) :: rest
      (v, rem') :: picksAux (pre ++ [(v, c + 1)]) rest

def picks (rem : List (Nat × Nat)) : List (Nat × List (Nat × Nat)) := picksAux [] rem

theorem count_expandMS_append (a b : List (Nat × Nat)) (x : Nat) :
    (expandMS (a ++ b)).count x = (expandMS a).count x + (expandMS b).count x := by
  induction a with
  | nil => simp [expandMS]
  | cons p ps ih =>
    rcases p with ⟨v, c⟩
    simp only [List.cons_append, expandMS, List.count_append, ih]; omega

theorem mem_picksAux_of_mem (v : Nat) :
    ∀ (pre suf : List (Nat × Nat)),
      v ∈ expandMS suf →
      ∃ rem', (v, rem') ∈ picksAux pre suf ∧
        ∀ x, (expandMS (pre ++ suf)).count x = (v :: expandMS rem').count x
  | _, [], hv => by simp [expandMS] at hv
  | pre, (u, 0) :: rest, hv => by
    simp only [expandMS, List.replicate_zero, List.nil_append] at hv
    obtain ⟨rem', hmem, hcnt⟩ := mem_picksAux_of_mem v (pre ++ [(u, 0)]) rest hv
    refine ⟨rem', hmem, fun x => ?_⟩
    have h1 := hcnt x
    simp only [List.append_assoc, List.singleton_append] at h1
    exact h1
  | pre, (u, c + 1) :: rest, hv => by
    simp only [expandMS, List.mem_append, List.mem_replicate] at hv
    rcases hv with ⟨_, rfl⟩ | hrest
    · refine ⟨if c = 0 then pre ++ rest else pre ++ (v, c) :: rest, List.mem_cons_self, fun x => ?_⟩
      by_cases hc : c = 0
      · subst hc
        simp only [↓reduceIte, count_expandMS_append, expandMS, List.replicate_succ,
          List.replicate_zero, List.cons_append, List.nil_append, List.count_cons]
        omega
      · simp only [hc, ↓reduceIte, count_expandMS_append, expandMS, List.replicate_succ,
          List.cons_append, List.count_cons, List.count_append]
        omega
    · obtain ⟨rem', hmem, hcnt⟩ := mem_picksAux_of_mem v (pre ++ [(u, c + 1)]) rest hrest
      refine ⟨rem', List.mem_cons_of_mem _ hmem, fun x => ?_⟩
      have h1 := hcnt x
      simp only [List.append_assoc, List.singleton_append] at h1
      exact h1

theorem mem_picks_of_mem {v : Nat} {rem : List (Nat × Nat)} (hv : v ∈ expandMS rem) :
    ∃ rem', (v, rem') ∈ picks rem ∧
      ∀ x, (expandMS rem).count x = (v :: expandMS rem').count x :=
  mem_picksAux_of_mem v [] rem hv

/-- Sequentially run `f` over every `(v, rem')` choice, threading the certificate stream `cs`. -/
def runPicks (ps : List (Nat × List (Nat × Nat)))
    (f : Nat → List (Nat × Nat) → List Nat → Option (List Nat))
    (cs : List Nat) : Option (List Nat) :=
  match ps with
  | [] => some cs
  | (v, rem') :: rest =>
      match f v rem' cs with
      | none => none
      | some cs' => runPicks rest f cs'

theorem runPicks_sound {ps : List (Nat × List (Nat × Nat))}
    {f : Nat → List (Nat × Nat) → List Nat → Option (List Nat)}
    {cs csOut : List Nat}
    (h : runPicks ps f cs = some csOut) :
    ∀ p ∈ ps, ∃ cs1 cs2, f p.1 p.2 cs1 = some cs2 := by
  induction ps generalizing cs with
  | nil => intro p hp; cases hp
  | cons q rest ih =>
    unfold runPicks at h
    cases hf : f q.1 q.2 cs with
    | none => rw [hf] at h; cases h
    | some cs' =>
      rw [hf] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨cs, cs', hf⟩
      · exact ih h p hp

/-- 7-slot multiset-permutation walker after fixing `n0` and slot 1 (`n1`). Enables splitting
large bad shapes (`> 800` profiles) across `picks rem8` so every single `decide +kernel`
theorem checks at most `~720` profiles (`< 1 GB` peak RSS). -/
noncomputable def walk7 (tree : KeyTree) (res : List (List Nat)) (k baseKey n0 n1 : Nat)
    (rem7 : List (Nat × Nat)) (cs : List Nat) : Option (List Nat) :=
  runPicks (picks rem7) (fun n2 rem6 cs =>
    Bool.rec (some cs) (
      runPicks (picks rem6) (fun n3 rem5 cs =>
      runPicks (picks rem5) (fun n4 rem4 cs =>
      runPicks (picks rem4) (fun n5 rem3 cs =>
      runPicks (picks rem3) (fun n6 rem2 cs =>
      runPicks (picks rem2) (fun n7 rem1 cs =>
      runPicks (picks rem1) (fun n8 _ cs =>
        Bool.rec (some cs) (
          match cs with
          | [] => none
          | code :: rest =>
              Bool.rec none (some rest)
                (leafOK tree res k baseKey n0 n1 n2 n3 n4 n5 n6 n7 n8 code)
        ) (isCanonMax n0 n1 n2 n3 n4 n5 n6 n7 n8)
      ) cs) cs) cs) cs) cs) cs
    ) (Nat.ble n2 n1)
  ) cs

/-- 8-slot multiset-permutation walker for one bad shape `sh` with fixed max `n0` and remaining
8-element multiset `rem8`. Prunes `n2 > n1` immediately at slot 2, checks `isCanonMax` at the leaf,
and consumes one certificate per `CanonMax` profile from `cs`. -/
noncomputable def walk8 (tree : KeyTree) (res : List (List Nat)) (k baseKey n0 : Nat)
    (rem8 : List (Nat × Nat)) (cs : List Nat) : Option (List Nat) :=
  runPicks (picks rem8) (fun n1 rem7 cs => walk7 tree res k baseKey n0 n1 rem7 cs) cs

/-- One-shot kernel check verifying that EVERY `CanonMax` profile of bad shape `sh` is covered
by `tree` (via coalescing) or `res` (explicit split-block residuals). -/
noncomputable def walkBadShapeOK (tree : KeyTree) (res : List (List Nat)) (k : Nat)
    (sh : List Nat) (n0 : Nat) (rem8 : List (Nat × Nat)) (cs : List Nat) : Bool :=
  let flat := expandMS rem8
  decide (flat.length = 8) &&
  flat.all (fun x => decide (x ≤ n0)) &&
  decide (sortNZ (n0 :: flat) = sh) &&
  (walk8 tree res k (shapeKey sh) n0 rem8 cs).isSome

/-- Every `CanonMax` profile of shape `sh` is covered by `goodShapes` or `res`. -/
def BadShapeCovered (k : Nat) (goodShapes res : List (List Nat)) (sh : List Nat) : Prop :=
  ∀ n : Fin 9 → Nat, CanonMax n → shapeOf n = sh → ProfileCovered k goodShapes res n

theorem count_zero_of_length_eq {a b : List Nat} (hlen : a.length = b.length)
    (hpos : ∀ d, 0 < d → a.count d = b.count d) : a.count 0 = b.count 0 := by
  have hsum : ∀ l : List Nat, l.length = l.count 0 + (l.filter (fun x => x != 0)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons y ys ih =>
      rw [List.length_cons, List.count_cons, List.filter_cons]
      by_cases hy : y = 0
      · subst hy; simp [ih]; omega
      · have hne : ((y == 0) : Bool) = false := beq_false_of_ne hy
        have hnz : (y != 0) = true := by simp [hy]
        simp [hne, hnz, ih]; omega
  have hflt : (a.filter (fun x => x != 0)).length = (b.filter (fun x => x != 0)).length := by
    have hsort_len : ∀ l : List Nat, (sortNZ l).length = (l.filter (fun x => x != 0)).length := by
      intro l
      induction l with
      | nil => rfl
      | cons y ys ih =>
        unfold sortNZ; rw [List.filter_cons]
        by_cases hy : y = 0
        · subst hy; simp [ih]
        · simp [hy, length_insN, ih]
    rw [← hsort_len a, ← hsort_len b]
    have hseq : sortNZ a = sortNZ b := by
      apply eq_of_isSortedFrom_count (sortNZ_sorted a) (sortNZ_sorted b)
      intro d
      by_cases hd0 : d = 0
      · subst hd0
        have ha0 : (sortNZ a).count 0 = 0 := List.count_eq_zero.mpr fun h0 => by
          have := mem_ge_of_isSortedFrom (sortNZ_sorted a) 0 h0; omega
        have hb0 : (sortNZ b).count 0 = 0 := List.count_eq_zero.mpr fun h0 => by
          have := mem_ge_of_isSortedFrom (sortNZ_sorted b) 0 h0; omega
        rw [ha0, hb0]
      · rw [count_sortNZ d (by omega), count_sortNZ d (by omega)]
        exact hpos d (by omega)
    rw [hseq]
  have ha := hsum a
  have hb := hsum b
  omega

theorem list_max_eq_of_counts {a b : Nat} {la lb : List Nat}
    (ha : ∀ x ∈ la, x ≤ a) (hb : ∀ x ∈ lb, x ≤ b)
    (hc : ∀ d, (a :: la).count d = (b :: lb).count d) : a = b := by
  have ha_mem : a ∈ b :: lb := List.count_pos_iff.mp (by rw [← hc a, List.count_cons_self]; omega)
  have hb_mem : b ∈ a :: la := List.count_pos_iff.mp (by rw [hc b, List.count_cons_self]; omega)
  have h1 : a ≤ b := by
    rcases List.mem_cons.mp ha_mem with rfl | h
    · exact Nat.le_refl _
    · exact hb a h
  have h2 : b ≤ a := by
    rcases List.mem_cons.mp hb_mem with rfl | h
    · exact Nat.le_refl _
    · exact ha b h
  omega

theorem pick_step {v : Nat} {tail : List Nat} {rem : List (Nat × Nat)}
    (hcnt : ∀ x, (expandMS rem).count x = (v :: tail).count x) :
    ∃ rem', (v, rem') ∈ picks rem ∧ ∀ x, (expandMS rem').count x = tail.count x := by
  have hv : v ∈ expandMS rem := List.count_pos_iff.mp (by rw [hcnt v, List.count_cons_self]; omega)
  obtain ⟨rem', hmem, hstep⟩ := mem_picks_of_mem hv
  refine ⟨rem', hmem, fun x => ?_⟩
  have h1 := hcnt x
  have h2 := hstep x
  simp only [List.count_cons] at h1 h2
  omega

/-- **Soundness of `walkBadShapeOK`.** -/
theorem badShapeCovered_of_ok {tree : KeyTree} (hv : tree.valid = true)
    {res : List (List Nat)} {k : Nat} {sh : List Nat} {n0 : Nat}
    {rem8 : List (Nat × Nat)} {cs : List Nat}
    (hok : walkBadShapeOK tree res k sh n0 rem8 cs = true) :
    BadShapeCovered k tree.vals res sh := by
  unfold walkBadShapeOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hlen8, hmax_rem⟩, hsort_sh⟩, hwalk_some⟩ := hok
  cases hwalk : walk8 tree res k (shapeKey sh) n0 rem8 cs with
  | none => rw [hwalk] at hwalk_some; cases hwalk_some
  | some csOut =>
    intro n hcm hsh
    -- Step 1: `toList9 n` and `n0 :: expandMS rem8` have identical counts for ALL `d`
    have hsort_eq : sortNZ (toList9 n) = sortNZ (n0 :: expandMS rem8) := by
      rw [← shapeOf_eq_sortNZ, hsh, hsort_sh]
    have hpos_cnt : ∀ d, 0 < d → (toList9 n).count d = (n0 :: expandMS rem8).count d := fun d hd => by
      rw [← count_sortNZ d hd (toList9 n), ← count_sortNZ d hd (n0 :: expandMS rem8), hsort_eq]
    have hlen_eq : (toList9 n).length = (n0 :: expandMS rem8).length := by
      simp [toList9, hlen8]
    have hall_cnt : ∀ d, (toList9 n).count d = (n0 :: expandMS rem8).count d := fun d => by
      by_cases hd0 : d = 0
      · subst hd0; exact count_zero_of_length_eq hlen_eq hpos_cnt
      · exact hpos_cnt d (by omega)
    -- Step 2: `n 0 = n0` since both are maxima of the same multiset
    have hmax_n : ∀ x ∈ [n 1, n 2, n 3, n 4, n 5, n 6, n 7, n 8], x ≤ n 0 := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact canonMax_max hcm 1
      · exact canonMax_max hcm 2
      · exact canonMax_max hcm 3
      · exact canonMax_max hcm 4
      · exact canonMax_max hcm 5
      · exact canonMax_max hcm 6
      · exact canonMax_max hcm 7
      · exact canonMax_max hcm 8
    have hn0 : n 0 = n0 := list_max_eq_of_counts hmax_n hmax_rem hall_cnt
    have hrem8 : ∀ x, (expandMS rem8).count x = [n 1, n 2, n 3, n 4, n 5, n 6, n 7, n 8].count x := fun x => by
      have h := hall_cnt x
      change (n 0 :: [n 1, n 2, n 3, n 4, n 5, n 6, n 7, n 8]).count x = (n0 :: expandMS rem8).count x at h
      rw [hn0] at h
      conv at h => lhs; rw [List.count_cons]
      conv at h => rhs; rw [List.count_cons]
      omega
    -- Step 3: thread the 8 picks `(n 1)..(n 8)` through `walk8`
    obtain ⟨rem7, hp1, hrem7⟩ := pick_step hrem8
    obtain ⟨rem6, hp2, hrem6⟩ := pick_step hrem7
    obtain ⟨rem5, hp3, hrem5⟩ := pick_step hrem6
    obtain ⟨rem4, hp4, hrem4⟩ := pick_step hrem5
    obtain ⟨rem3, hp5, hrem3⟩ := pick_step hrem4
    obtain ⟨rem2, hp6, hrem2⟩ := pick_step hrem3
    obtain ⟨rem1, hp7, hrem1⟩ := pick_step hrem2
    obtain ⟨rem0, hp8, _⟩ := pick_step hrem1
    unfold walk8 at hwalk
    obtain ⟨cs1, cs1', h1⟩ := runPicks_sound hwalk (n 1, rem7) hp1
    obtain ⟨cs2, cs2', h2⟩ := runPicks_sound h1 (n 2, rem6) hp2
    rw [brec_ble, ite_eq_left (canonMax_n2_le_n1 hcm)] at h2
    obtain ⟨cs3, cs3', h3⟩ := runPicks_sound h2 (n 3, rem5) hp3
    obtain ⟨cs4, cs4', h4⟩ := runPicks_sound h3 (n 4, rem4) hp4
    obtain ⟨cs5, cs5', h5⟩ := runPicks_sound h4 (n 5, rem3) hp5
    obtain ⟨cs6, cs6', h6⟩ := runPicks_sound h5 (n 6, rem2) hp6
    obtain ⟨cs7, cs7', h7⟩ := runPicks_sound h6 (n 7, rem1) hp7
    obtain ⟨cs8, cs8', h8⟩ := runPicks_sound h7 (n 8, rem0) hp8
    rw [← hn0, isCanonMax_of_canonMax hcm] at h8
    cases cs8 with
    | nil => cases h8
    | cons code rest =>
      dsimp only at h8
      cases hl : leafOK tree res k (shapeKey sh) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) code with
      | false => rw [hl] at h8; cases h8
      | true =>
        have hbase : shapeKey sh = shapeKey (toList9 n) := by
          rw [← hsh, shapeOf_eq_sortNZ, shapeKey_sortNZ]
        exact leafOK_sound hv hbase hl

/-! ## Top-level universal theorem (`statement_of_walkK`) -/

/-- **Unconditional `TokushigeProblem.Statement k`** from:
* `goodTree`: a valid `KeyTree` whose stored shapes are all `ShapeCertified k`;
* `allPartsCovered (3 * k + 1) goodTree badShapes = true` (zero-walk ordinary bypass);
* `BadShapeCovered k goodTree.vals res sh` for every `sh ∈ badShapes`; and
* `Solvable k u` for every centre sequence whose profile lies in `res`. -/
theorem statement_of_walkK {k : Nat} (hk : 2 ≤ k)
    (goodTree : KeyTree) (hvalid : goodTree.valid = true)
    (hgood : ∀ sh ∈ goodTree.vals, ShapeCertified k sh)
    (badShapes : List (List Nat))
    (hparts : allPartsCovered (3 * k + 1) goodTree badShapes = true)
    (res : List (List Nat))
    (hbad : ∀ sh ∈ badShapes, BadShapeCovered k goodTree.vals res sh)
    (hres : ∀ u : Fin (3 * k + 1) → Word, (∀ j, (u j).length = 3 * k + 1) →
      toList9 (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) ∈ res →
      Solvable k u) :
    Statement k := by
  intro u hu
  obtain ⟨u', hu', hcm, hsolv⟩ := exists_canonMax hk u hu
  apply hsolv
  let n := profile (u' ⟨0, by omega⟩) (u' ⟨1, by omega⟩) (u' ⟨2, by omega⟩)
  have hsum : sum9 n = 3 * k + 1 := sum9_profile _ _ _ (hu' _) (hu' _) (hu' _)
  rcases shapeOf_mem_good_or_bad hvalid hparts hsum with hInGood | hInBad
  · exact statement_of_shapeCertified_ordinary hk u' hu' (hgood _ hInGood)
  · rcases hbad _ hInBad n hcm rfl with ⟨β, φ, hbgood, hband⟩ | hInRes
    · exact statement_of_shapeCertified_blocks hk u' hu' β φ (hgood _ hbgood) hband
    · exact hres u' hu' hInRes

/-- **Soundness of per-`n1`-pick sharded `walk7` checks** for large bad shapes (`> 800` profiles). -/
theorem badShapeCovered_of_picks {tree : KeyTree} (hv : tree.valid = true)
    {res : List (List Nat)} {k : Nat} {sh : List Nat} {n0 : Nat}
    {rem8 : List (Nat × Nat)}
    (hmeta : (let flat := expandMS rem8;
      decide (flat.length = 8) && flat.all (fun x => decide (x ≤ n0)) &&
      decide (sortNZ (n0 :: flat) = sh)) = true)
    (hpicks : ∀ p ∈ picks rem8, ∃ cs, (walk7 tree res k (shapeKey sh) n0 p.1 p.2 cs).isSome = true) :
    BadShapeCovered k tree.vals res sh := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmeta
  obtain ⟨⟨hlen8, hmax_rem⟩, hsort_sh⟩ := hmeta
  intro n hcm hsh
  have hsort_eq : sortNZ (toList9 n) = sortNZ (n0 :: expandMS rem8) := by
    rw [← shapeOf_eq_sortNZ, hsh, hsort_sh]
  have hpos_cnt : ∀ d, 0 < d → (toList9 n).count d = (n0 :: expandMS rem8).count d := fun d hd => by
    rw [← count_sortNZ d hd (toList9 n), ← count_sortNZ d hd (n0 :: expandMS rem8), hsort_eq]
  have hlen_eq : (toList9 n).length = (n0 :: expandMS rem8).length := by
    simp [toList9, hlen8]
  have hall_cnt : ∀ d, (toList9 n).count d = (n0 :: expandMS rem8).count d := fun d => by
    by_cases hd0 : d = 0
    · subst hd0; exact count_zero_of_length_eq hlen_eq hpos_cnt
    · exact hpos_cnt d (by omega)
  have hmax_n : ∀ x ∈ [n 1, n 2, n 3, n 4, n 5, n 6, n 7, n 8], x ≤ n 0 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact canonMax_max hcm 1
    · exact canonMax_max hcm 2
    · exact canonMax_max hcm 3
    · exact canonMax_max hcm 4
    · exact canonMax_max hcm 5
    · exact canonMax_max hcm 6
    · exact canonMax_max hcm 7
    · exact canonMax_max hcm 8
  have hn0 : n 0 = n0 := list_max_eq_of_counts hmax_n hmax_rem hall_cnt
  have hrem8 : ∀ x, (expandMS rem8).count x = [n 1, n 2, n 3, n 4, n 5, n 6, n 7, n 8].count x := fun x => by
    have h := hall_cnt x
    change (n 0 :: [n 1, n 2, n 3, n 4, n 5, n 6, n 7, n 8]).count x = (n0 :: expandMS rem8).count x at h
    rw [hn0] at h
    conv at h => lhs; rw [List.count_cons]
    conv at h => rhs; rw [List.count_cons]
    omega
  obtain ⟨rem7, hp1, hrem7⟩ := pick_step hrem8
  obtain ⟨rem6, hp2, hrem6⟩ := pick_step hrem7
  obtain ⟨rem5, hp3, hrem5⟩ := pick_step hrem6
  obtain ⟨rem4, hp4, hrem4⟩ := pick_step hrem5
  obtain ⟨rem3, hp5, hrem3⟩ := pick_step hrem4
  obtain ⟨rem2, hp6, hrem2⟩ := pick_step hrem3
  obtain ⟨rem1, hp7, hrem1⟩ := pick_step hrem2
  obtain ⟨rem0, hp8, _⟩ := pick_step hrem1
  obtain ⟨cs1, hsome⟩ := hpicks (n 1, rem7) hp1
  cases h1 : walk7 tree res k (shapeKey sh) n0 (n 1) rem7 cs1 with
  | none => rw [h1] at hsome; cases hsome
  | some cs1' =>
    unfold walk7 at h1
    obtain ⟨cs2, cs2', h2⟩ := runPicks_sound h1 (n 2, rem6) hp2
    rw [brec_ble, ite_eq_left (canonMax_n2_le_n1 hcm)] at h2
    obtain ⟨cs3, cs3', h3⟩ := runPicks_sound h2 (n 3, rem5) hp3
    obtain ⟨cs4, cs4', h4⟩ := runPicks_sound h3 (n 4, rem4) hp4
    obtain ⟨cs5, cs5', h5⟩ := runPicks_sound h4 (n 5, rem3) hp5
    obtain ⟨cs6, cs6', h6⟩ := runPicks_sound h5 (n 6, rem2) hp6
    obtain ⟨cs7, cs7', h7⟩ := runPicks_sound h6 (n 7, rem1) hp7
    obtain ⟨cs8, cs8', h8⟩ := runPicks_sound h7 (n 8, rem0) hp8
    rw [← hn0, isCanonMax_of_canonMax hcm] at h8
    cases cs8 with
    | nil => cases h8
    | cons code rest =>
      dsimp only at h8
      cases hl : leafOK tree res k (shapeKey sh) (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) code with
      | false => rw [hl] at h8; cases h8
      | true =>
        have hbase : shapeKey sh = shapeKey (toList9 n) := by
          rw [← hsh, shapeOf_eq_sortNZ, shapeKey_sortNZ]
        exact leafOK_sound hv hbase hl

/-- `O(N log N)` partition coverage check using `KeyTree.hasKey` for BOTH good and bad shapes
(replaces the `O(N²)` linear `badShapes.contains` scan, cutting `WalkAll` RSS from `14.3 GB` to `< 1 GB`). -/
noncomputable def allPartsCoveredTree (n : Nat) (goodTree badTree : KeyTree) : Bool :=
  (enumParts 9 n 1).all fun s =>
    let k := shapeKey s
    goodTree.hasKey k || badTree.hasKey k

theorem shapeOf_mem_good_or_bad_tree {n : Nat} {goodTree badTree : KeyTree}
    (hvGood : goodTree.valid = true) (hvBad : badTree.valid = true)
    (hcov : allPartsCoveredTree n goodTree badTree = true)
    {p : Fin 9 → Nat} (hsum : sum9 p = n) :
    shapeOf p ∈ goodTree.vals ∨ shapeOf p ∈ badTree.vals := by
  have hsort : isSortedFrom 1 (shapeOf p) = true := by
    rw [shapeOf_eq_sortNZ]; exact sortNZ_sorted _
  have hlen : (shapeOf p).length ≤ 9 := by
    rw [shapeOf_eq_sortNZ]; have := length_sortNZ_le (toList9 p); simpa [toList9] using this
  have hmem : shapeOf p ∈ enumParts 9 n 1 := by
    rw [shapeOf_eq_sortNZ]
    exact mem_enumParts (sortNZ_sorted _) (Nat.le_refl 1)
      (by have := length_sortNZ_le (toList9 p); simpa [toList9] using this)
      (by rw [sum_sortNZ, sum_toList9, hsum])
  have h := List.all_eq_true.mp hcov (shapeOf p) hmem
  rcases Bool.or_eq_true _ _ |>.mp h with hg | hb
  · obtain ⟨v, hv, hvs, hvl, hvk⟩ := KeyTree.hasKey_sound hvGood hg
    have heq : v = shapeOf p := shapeKey_inj hvs hsort hvl hlen hvk
    exact Or.inl (heq ▸ hv)
  · obtain ⟨v, hv, hvs, hvl, hvk⟩ := KeyTree.hasKey_sound hvBad hb
    have heq : v = shapeOf p := shapeKey_inj hvs hsort hvl hlen hvk
    exact Or.inr (heq ▸ hv)

/-- Structurally-recursive `O(N log N)` merge sort by `shapeKey` for `O(N log N)` subset checks
`tree.vals == sortByKey shapes`. -/
def mergeByKey : Nat → List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys =>
    if x.1 ≤ y.1 then x :: mergeByKey f xs (y :: ys)
    else y :: mergeByKey f (x :: xs) ys

theorem mem_mergeByKey {a : Nat × List Nat} : ∀ {f : Nat} {xs ys : List (Nat × List Nat)},
    a ∈ mergeByKey f xs ys → a ∈ xs ∨ a ∈ ys
  | 0, _, _, h => List.mem_append.mp h
  | _ + 1, [], _, h => Or.inr h
  | _ + 1, _ :: _, [], h => Or.inl h
  | f + 1, x :: xs, y :: ys, h => by
    simp only [mergeByKey] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl List.mem_cons_self
      · rcases mem_mergeByKey h' with hx | hy
        · exact Or.inl (List.mem_cons_of_mem _ hx)
        · exact Or.inr hy
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inr List.mem_cons_self
      · rcases mem_mergeByKey h' with hx | hy
        · exact Or.inl hx
        · exact Or.inr (List.mem_cons_of_mem _ hy)

def mergePairs : List (List (Nat × List Nat)) → List (List (Nat × List Nat))
  | a :: b :: rest => mergeByKey (a.length + b.length) a b :: mergePairs rest
  | l => l

theorem mem_mergePairs {x : Nat × List Nat} : ∀ {ls : List (List (Nat × List Nat))},
    (∃ a ∈ mergePairs ls, x ∈ a) → ∃ a ∈ ls, x ∈ a
  | [], ⟨_, h, _⟩ => by cases h
  | [a], h => h
  | a :: b :: rest, ⟨c, hc, hxc⟩ => by
    simp only [mergePairs, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · rcases mem_mergeByKey hxc with ha | hb
      · exact ⟨a, List.mem_cons_self, ha⟩
      · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hb⟩
    · obtain ⟨d, hd, hxd⟩ := mem_mergePairs ⟨c, hc', hxc⟩
      exact ⟨d, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd), hxd⟩

def mergeAll : Nat → List (List (Nat × List Nat)) → List (Nat × List Nat)
  | 0, [] => []
  | 0, a :: _ => a
  | _ + 1, [] => []
  | _ + 1, [a] => a
  | fuel + 1, ls => mergeAll fuel (mergePairs ls)

theorem mem_mergeAll {x : Nat × List Nat} : ∀ {fuel : Nat} {ls : List (List (Nat × List Nat))},
    x ∈ mergeAll fuel ls → ∃ a ∈ ls, x ∈ a
  | 0, [], h => by cases h
  | 0, a :: _, h => ⟨a, List.mem_cons_self, h⟩
  | _ + 1, [], h => by cases h
  | _ + 1, [a], h => ⟨a, List.mem_cons_self, h⟩
  | fuel + 1, a :: b :: rest, h => mem_mergePairs (mem_mergeAll h)

def sortByKey (l : List (List Nat)) : List (List Nat) :=
  (mergeAll 12 (l.map fun s => [(shapeKey s, s)])).map Prod.snd

theorem mem_of_mem_sortByKey {l : List (List Nat)} {x : List Nat} (h : x ∈ sortByKey l) : x ∈ l := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  obtain ⟨a, ha, hpa⟩ := mem_mergeAll hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa
  exact hpa ▸ hs

/-- **Top-level universal theorem (`statement_of_walkK_tree`)** using `O(N log N)` `KeyTree` lookup
for both good and bad shapes. -/
theorem statement_of_walkK_tree {k : Nat} (hk : 2 ≤ k)
    (goodTree : KeyTree) (hvalidGood : goodTree.valid = true)
    (hgood : ∀ sh ∈ goodTree.vals, ShapeCertified k sh)
    (badTree : KeyTree) (hvalidBad : badTree.valid = true)
    (hparts : allPartsCoveredTree (3 * k + 1) goodTree badTree = true)
    (res : List (List Nat))
    (hbad : ∀ sh ∈ badTree.vals, BadShapeCovered k goodTree.vals res sh)
    (hres : ∀ u : Fin (3 * k + 1) → Word, (∀ j, (u j).length = 3 * k + 1) →
      toList9 (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) ∈ res →
      Solvable k u) :
    Statement k := by
  intro u hu
  obtain ⟨u', hu', hcm, hsolv⟩ := exists_canonMax hk u hu
  apply hsolv
  let n := profile (u' ⟨0, by omega⟩) (u' ⟨1, by omega⟩) (u' ⟨2, by omega⟩)
  have hsum : sum9 n = 3 * k + 1 := sum9_profile _ _ _ (hu' _) (hu' _) (hu' _)
  rcases shapeOf_mem_good_or_bad_tree hvalidGood hvalidBad hparts hsum with hInGood | hInBad
  · exact statement_of_shapeCertified_ordinary hk u' hu' (hgood _ hInGood)
  · rcases hbad _ hInBad n hcm rfl with ⟨β, φ, hbgood, hband⟩ | hInRes
    · exact statement_of_shapeCertified_blocks hk u' hu' β φ (hgood _ hbgood) hband
    · exact hres u' hu' hInRes

end TokushigeWalkK

