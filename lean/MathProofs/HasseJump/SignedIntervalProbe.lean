import MathProofs.HasseJump.BagReportCheck
import MathProofs.HasseJump.SignedIntervalOrder

/-! # Searching two orders with the same increasing guess

Test both separator constructions at the current guess. Stop at the first
success of either one. Only this choice of order is used for compilation.
The input order wins ties. We do not assume the tests are monotone.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Frontier.Transfer.Traversal
open Targets (Source)

def testEither (x : Source) (t : ℕ) := probeAt x.1 t || probeAt (thin x) t

def stop (x : Source) := seek (testEither x) x.1.code.N 0

def originalFirst (x : Source) := probeAt x.1 (stop x)

def first (x : Source) := min (guess x.1.code) (guess (thin x).code)

noncomputable def width (x : Source) :=
  min (treewidth (HasseAdj x.1.code.rel)) (treewidth (HasseAdj (thin x).code.rel))

variable (x : Source)

theorem first_hit : testEither x (first x) = true := by
  unfold first testEither
  rcases le_total (guess x.1.code) (guess (thin x).code) with h | h
  · rw [min_eq_left h,probeAt_guess,Bool.true_or]
  · rw [min_eq_right h,probeAt_guess,Bool.or_true]

theorem first_le : first x ≤ width x :=
  le_min ((min_le_left _ _).trans (guess_spec x.1).1)
    ((min_le_right _ _).trans (guess_spec (thin x)).1)

theorem stop_hit : stop x ≤ first x ∧ testEither x (stop x) = true := by
  have cap : treewidth (HasseAdj x.1.code.rel) ≤ x.1.code.N := by
    let G := HasseAdj x.1.code.rel
    have h := treewidthLE_of_treedepth (treedepthLE_card G)
    refine (Nat.sInf_le (s := {t | TreewidthLE G t}) h).trans ?_
    rw [Fintype.card_fin]
    exact Nat.sub_le _ _
  refine seek_spec (testEither x) x.1.code.N 0 (first x) (Nat.zero_le _) ?_ (first_hit x)
  rw [Nat.zero_add]
  exact (first_le x).trans ((min_le_left _ _).trans cap)

theorem stop_eq : stop x = first x := by
  obtain ⟨le,hit⟩ := stop_hit x
  refine le_antisymm le ?_
  rcases Bool.or_eq_true_iff.mp hit with h | h
  · exact (min_le_left _ _).trans (guess_le_probe x.1 h)
  · exact (min_le_right _ _).trans (guess_le_probe (thin x) h)

theorem originalFirst_iff :
    originalFirst x = true ↔ guess x.1.code ≤ guess (thin x).code := by
  rw [originalFirst,stop_eq,first]
  constructor
  · exact fun h => (guess_le_probe _ h).trans (min_le_right _ _)
  · intro h
    rw [min_eq_left h,probeAt_guess]

theorem chosen_le :
    treewidth (HasseAdj (bif originalFirst x then x.1 else thin x).code.rel) ≤
      5 * (width x + 1) := by
  have low {P : Poset} (h : probeAt P (stop x) = true) :
      treewidth (HasseAdj P.code.rel) ≤ 5 * (width x + 1) := by
    have a : treewidth (HasseAdj P.code.rel) ≤ 5 * (guess P.code + 1) :=
      (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
    exact a.trans (Nat.mul_le_mul_left 5 (Nat.succ_le_succ
      ((guess_le_probe P h).trans ((stop_hit x).1.trans (first_le x)))))
  cases e : originalFirst x with
  | true => exact low (P := x.1) e
  | false =>
    have m := Bool.or_eq_true_iff.mp (stop_hit x).2
    exact low (P := thin x) (m.resolve_left (Bool.eq_false_iff.mp e))

end HasseJump.Clique.Active.Interval
