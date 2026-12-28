import MathProofs.DyadicRank.StoredSynthReverse
import Mathlib.Data.Finset.Sort

/-! Use ordered sums throughout the reference evaluator. No
enumeration of a quotient by an arbitrary list representative
is needed to generate the target of the finite search. -/
namespace DyadicRank.StoredSynth
open Tape Tape.Formula Finset
open Sieve.Pinned (allowed eligible circuit pairFormula middleInputs)
open StoredJet (Program Site)
variable {I R : Type} [CommRing R] {n p : ℕ}

def ordered (s : Finset (Fin n)) (f : Fin n → Formula I) :=
  collect f (s.sort (· ≤ ·))

theorem ordered_eq (s : Finset (Fin n)) (f : Fin n → Formula I) (x : I → R) :
    value x (ordered s f) = ∑ j ∈ s, value x (f j) := by
  rw [ordered,value_collect,← sum_map_toList]
  exact ((s.sort_perm_toList (· ≤ ·)).map _).sum_eq

def distinct (s : Finset (Fin n)) : (p : ℕ) → (Fin p → Fin n → Formula I) → Formula I
  | 0, _ => .lit 1
  | p+1, w =>
    let free := Formula.node true (ordered s (w 0)) (distinct s p (fun j => w j.succ))
    let bad := ordered univ fun i : Fin p => distinct s p (combine w i)
    .node false free (.node true bad (.lit (-1)))

theorem distinct_eq (s : Finset (Fin n)) (x : I → R)
    (p : ℕ) (w : Fin p → Fin n → Formula I) :
    value x (distinct s p w) = value x (inject s p w) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [distinct,inject,value,ordered_eq,value_gather,ih]

def target (N : Fin n → List (Fin n)) (p : ℕ) : Formula (Site n p) :=
  ordered univ fun x => ordered univ fun y =>
    if x ≠ y ∧ p ≤ (allowed N x y).card then
      .node true (.node true (.leaf (.inl false,x)) (.leaf (.inl true,y)))
        (distinct (allowed N x y) p (middleInputs n p))
    else .lit 0

theorem target_eq (N : Fin n → List (Fin n)) (v : Site n p → R) :
    value v (target N p) = value v (circuit N p) := by
  simp only [target,ordered_eq,circuit,value_gather,eligible,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : x ≠ y ∧ p ≤ (allowed N x y).card
  · simp only [if_pos h,pairFormula,value,distinct_eq]
  · simp [h,value]

def baseline (N : Fin n → List (Fin n)) (p : ℕ) : Program n p :=
  let f := target N p
  ⟨f.peak,f.emit f.peak 0⟩

theorem baseline_eq (N : Fin n → List (Fin n)) (v : Site n p → R) :
    result (baseline N p) v = StoredCut.polynomial N p R v := by
  let f := target N p
  rw [StoredCut.apply_poly,← Sieve.Pinned.value_circuit,← target_eq]
  exact (emit_spec f.peak f 0 (initial f.peak v) (Nat.zero_add _).le).1

end DyadicRank.StoredSynth
