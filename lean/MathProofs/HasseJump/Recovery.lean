import MathProofs.HasseJump.Run
import MathProofs.HasseJump.Witness

/-!
# Reading an optimal bump set from a scheduled table value

Double every score and add a single membership bit at each refinement.
The original objective has priority over all appended bits together.
-/

namespace HasseJump
open Finset HasseTreedepth

variable {X : Type*} [DecidableEq X]

/-- The head decision is the least significant bit. -/
def refineWeights (w : X × X → ℕ) : List (X × X) → X × X → ℕ
  | [], e => w e
  | a :: l, e => 2 * refineWeights w l e + if e = a then 1 else 0

def readDecision : List (X × X) → ℕ → X × X → Bool
  | [], _, _ => false
  | a :: l, n, e => if e = a then n % 2 == 1 else readDecision l (n / 2) e

theorem refineWeights_bits (w : X × X → ℕ) {b : ℕ} (hw : ∀ e, w e < 2 ^ b)
    (l : List (X × X)) (e : X × X) : refineWeights w l e < 2 ^ (b + l.length) := by
  induction l with
  | nil => exact hw e
  | cons a l ih =>
    rw [List.length_cons, ← Nat.add_assoc, pow_succ, refineWeights]
    split <;> omega

variable [Fintype X] (w : X × X → ℕ)

theorem weight_cons (a : X × X) (l : List (X × X)) (T : X → X → Bool) :
    selectionWeight (refineWeights w (a :: l)) T =
      2 * selectionWeight (refineWeights w l) T + if T a.1 a.2 then 1 else 0 := by
  obtain ⟨x, y⟩ := a
  simp only [selectionWeight, refineWeights, sum_add_distrib, ← mul_sum]
  simp only [Finset.sum_ite_eq', mem_arcsOf]

theorem readDecision_weight (l : List (X × X)) (T : X → X → Bool)
    (e : X × X) (he : e ∈ l) :
    readDecision l (selectionWeight (refineWeights w l) T) e = T e.1 e.2 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [readDecision, weight_cons]
    split
    · subst e
      cases h : T a.1 a.2 <;> simp [Nat.add_mod]
    · rename_i h
      rw [show (2 * selectionWeight (refineWeights w l) T +
          (if T a.1 a.2 then 1 else 0)) / 2 = selectionWeight (refineWeights w l) T by
            split <;> omega]
      exact ih ((List.mem_cons.mp he).resolve_left h)

theorem weight_priority (l : List (X × X)) (T R : X → X → Bool)
    (h : selectionWeight (refineWeights w l) T ≤ selectionWeight (refineWeights w l) R) :
    selectionWeight w T ≤ selectionWeight w R := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    apply ih
    rw [weight_cons, weight_cons] at h
    split at h <;> split at h <;> omega

variable (lt : X → X → Prop) [DecidableRel lt]

/-- Run once with the bits for all ordered pairs of the supplied vertices. -/
def recoverBumps (xs : List X) (v0 : X) (S : Schedule X) : X → X → Bool :=
  let l := xs.product xs
  let n := weightedRun (refineWeights w l) allStates (coversB lt) v0 S
  fun x y => readDecision l n (x, y)

variable [IsStrictOrder X lt] {parent : X → Option X} {S : Schedule X}

theorem recoverBumps_correct (xs : List X) (ha : ∀ x, x ∈ xs)
    (hcomp : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
    (hS : IsSched parent S) (v0 : X) :
    ∃ u, u ∈ exts lt univ ∧ recoverBumps w lt xs v0 S = selOf lt (posUnder u) ∧
      ∀ v ∈ exts lt univ, bumpWeight lt w v ≤ bumpWeight lt w u := by
  let l := xs.product xs
  obtain ⟨u, hu, eq, best⟩ := weightedRun_optimal (refineWeights w l) hcomp hS v0
  refine ⟨u, hu, ?_, fun v hv => weight_priority w l _ _ ((best v hv).trans_eq eq)⟩
  funext x y
  unfold recoverBumps
  rw [eq]
  exact readDecision_weight w l _ (x, y) (List.mem_product.mpr ⟨ha x, ha y⟩)

/-- The bound applies to all stored scores, including intermediate subtrees. -/
theorem weightedStore_bits {b k : ℕ} (hw : ∀ e, w e < 2 ^ b)
    (hn : Fintype.card X < 2 ^ k) (hS : IsSched parent S) (v0 : X)
    {T : Table} (ht : T ∈ weightedStore w allStates (coversB lt) v0 S)
    {e : State × ℕ} (he : e ∈ T) : e.2 < 2 ^ (k + b) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hi' : i < S.length := by rwa [store_length] at hi
  have hc := store_correct w (v0 := v0) allStates (fun _ _ => Iff.rfl)
    (coversB lt) coversB_asym hS i hi'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hc
  obtain ⟨R, _, hr, hle, _⟩ := hc.real e he
  exact lt_of_le_of_lt hle (selectionWeight_bits w hw hn hr.2.1)

end HasseJump
