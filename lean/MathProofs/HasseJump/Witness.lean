import MathProofs.HasseJump.Contraction

/-!
# Executable reference search for weighted extensions

The supplied listing fixes tie order. This search enumerates permutations, so its
correctness does not give a parameterized running time.
-/

namespace HasseJump
open Finset HasseTreedepth

variable {X : Type*} [DecidableEq X] [Fintype X]
variable (lt : X → X → Prop) [DecidableRel lt] (w : X × X → ℕ)

def extensionList (xs : List X) : List (List X) :=
  xs.permutations.filter fun u => decide (u.Pairwise fun a b => ¬ lt b a)

theorem mem_extensionList {xs u : List X} (hd : xs.Nodup) (ha : ∀ x, x ∈ xs) :
    u ∈ extensionList lt xs ↔ u ∈ exts lt univ := by
  rw [extensionList, List.mem_filter, List.mem_permutations, decide_eq_true_eq, mem_exts]
  constructor
  · exact fun h => ⟨h.1.nodup_iff.mpr hd, fun x =>
      iff_of_true (h.1.mem_iff.mpr (ha x)) (mem_univ _), h.2⟩
  · exact fun h => ⟨(List.perm_ext_iff_of_nodup h.1 hd).2 fun x =>
      iff_of_true ((h.2.1 x).mpr (mem_univ _)) (ha x), h.2.2⟩

def bumpWeight (u : List X) := selectionWeight w (selOf lt (posUnder u))

def weightedWitness (xs : List X) : List X :=
  ((extensionList lt xs).argmax (bumpWeight lt w)).getD []

variable [IsStrictOrder X lt]

theorem weightedWitness_correct {xs : List X} (hd : xs.Nodup) (ha : ∀ x, x ∈ xs) :
    let u := weightedWitness lt w xs
    u ∈ exts lt univ ∧ Feasible (coversB lt) (selOf lt (posUnder u)) ∧
    (∀ v ∈ exts lt univ, bumpWeight lt w v ≤ bumpWeight lt w u) ∧
    ∀ T, Feasible (coversB lt) T → selectionWeight w T ≤ bumpWeight lt w u := by
  obtain ⟨v, hv, _, _, best⟩ := weighted_optimum lt w
  have mv := (mem_extensionList lt hd ha).2 hv
  unfold weightedWitness
  cases he : (extensionList lt xs).argmax (bumpWeight lt w) with
  | none =>
    rw [List.argmax_eq_none.mp he] at mv
    contradiction
  | some u =>
    have hm : u ∈ (extensionList lt xs).argmax (bumpWeight lt w) := he
    have hu := (mem_extensionList lt hd ha).1 (List.argmax_mem hm)
    exact ⟨hu, feasible_iff_realized.2 ⟨u, hu, fun _ _ h => h⟩,
      fun _ ht => List.le_of_mem_argmax ((mem_extensionList lt hd ha).2 ht) hm,
      fun T ht => le_trans (best T ht) (List.le_of_mem_argmax (f := bumpWeight lt w) mv hm)⟩

/-- A budget of b bits per arc and k bits for the vertex count suffices
for a b+k bit accumulator on every selection of outdegree at most one. -/
theorem selectionWeight_bits {b k : ℕ} (hw : ∀ e, w e < 2 ^ b)
    (hn : Fintype.card X < 2 ^ k) {T : X → X → Bool} (ho : OutOk T) :
    selectionWeight w T < 2 ^ (k + b) := by
  have hc : (arcsOf T).card < 2 ^ k := by
    change cardRel T < _
    rw [cardRel_eq_card_tailsOf T ho]
    exact lt_of_le_of_lt (card_le_univ _) hn
  rw [pow_add]
  exact lt_of_le_of_lt (sum_le_card_nsmul _ _ _ fun e _ => (hw e).le)
    (show (arcsOf T).card • (2 ^ b : ℕ) < _ by
      rw [smul_eq_mul]
      exact Nat.mul_lt_mul_of_pos_right hc (by positivity))

end HasseJump
