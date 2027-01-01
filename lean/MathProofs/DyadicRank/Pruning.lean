import MathProofs.DyadicRank.Cutoff
import MathProofs.DyadicRank.Layout

/-! At a cubic fallback, stop descending. Otherwise price the cheaper
of the Walsh and occupied-type expressions. These are charges for the
cut correction only, excluding the work of finding the tags. -/
noncomputable section
namespace DyadicRank.Binary
open Finset
variable {V : Type} [DecidableEq V]

def rectangle (N : V → List V) (vs : List V) :
    Matrix (left vs).toFinset (right vs).toFinset Bit :=
  Matrix.of fun i j => if j.val ∈ N i.val then 1 else 0

def smallShore (N : V → List V) (vs : List V) :=
  min (univ.image (rectangle N vs).row).card (univ.image (rectangle N vs).col).card

def sparsePrice (N : V → List V) (vs : List V) :=
  let m := ∑ i ∈ vs.toFinset, ((N i).toFinset ∩ vs.toFinset).card
  let q := max 1 (smallShore N vs)
  m*q + vs.length*q^2

def ranks (N : V → List V) (r : ℕ) : ℕ → List V → Prop
  | 0, _ => True
  | d+1, vs => 1 < vs.length → (rectangle N vs).rank ≤ r ∧
    ranks N r d (left vs) ∧ ranks N r d (right vs)

def prune (N : V → List V) : ℕ → List V → ℕ
  | 0, _ => 0
  | d+1, vs =>
    if vs.length ≤ 1 then 0 else
    match capped (rectangle N vs) vs.length with
    | none => vs.length^3
    | some u =>
      min (vs.length * 2^u.card) (sparsePrice N vs) +
        (prune N d (left vs) + prune N d (right vs))

theorem prune_step (N : V → List V) (d : ℕ) (vs : List V) (h : 1 < vs.length) :
    let a := vs.length
    let k := (rectangle N vs).rank
    prune N (d+1) vs =
      if 2^k ≤ a^2 then min (a * 2^k) (sparsePrice N vs) +
        (prune N d (left vs) + prune N d (right vs))
      else a^3 := by
  rw [prune, ite_eq_right (not_le.mpr h), capped_spec _ _ (by omega)]
  dsimp only
  by_cases e : 2^(rectangle N vs).rank ≤ vs.length^2
  · simp [e, (Pivot.selected (rectangle N vs)).1]
  · simp [e]

theorem prune_le (N : V → List V) (r d : ℕ) (vs : List V) (h : ranks N r d vs) :
    prune N d vs ≤ d * (vs.length * 2^r) := by
  induction d generalizing vs with
  | zero => simp [prune]
  | succ d ih =>
    by_cases ha : vs.length ≤ 1
    · simp [prune, ha]
    have hb := not_le.mp ha
    obtain ⟨hc,hl,hr⟩ := h hb
    have he := Nat.mul_le_mul_left vs.length (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
    rw [prune_step N d vs hb, Nat.succ_mul, add_comm (d * _)]
    split
    · refine Nat.add_le_add ((min_le_left _ _).trans he) ?_
      refine (Nat.add_le_add (ih _ hl) (ih _ hr)).trans_eq ?_
      rw [← Nat.mul_add, ← Nat.add_mul, ← List.length_append, join]
    next e =>
      rw [show vs.length^3 = vs.length * vs.length^2 by ring]
      exact (Nat.mul_le_mul_left _ (not_le.mp e).le).trans (he.trans (Nat.le_add_right _ _))

end DyadicRank.Binary
