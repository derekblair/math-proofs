import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! The grouped calls of Section 580. A word lists block identifiers,
newest role first. At each extension the only new identifier allowed
is the number of blocks already opened. -/
namespace DyadicRank.StoredBit

def opened : List ℕ → ℕ
  | [] => 0
  | i :: w => max (i + 1) (opened w)

def restricted : List ℕ → Prop
  | [] => True
  | i :: w => i ≤ opened w ∧ restricted w

def children (w : List ℕ) := (List.range (opened w + 1)).map (fun i => i :: w)

def partitions : ℕ → List (List ℕ)
  | 0 => [[]]
  | p + 1 => (partitions p).flatMap children

theorem opened_le {w : List ℕ} (h : restricted w) : opened w ≤ w.length := by
  induction w with
  | nil => exact le_refl _
  | cons i w ih =>
    rw [restricted] at h
    rw [opened, List.length_cons]
    have := ih h.2
    exact max_le (Nat.succ_le_succ (h.1.trans this)) (Nat.le.step this)

theorem mem_partitions (p : ℕ) (w : List ℕ) :
    w ∈ partitions p ↔ w.length = p ∧ restricted w := by
  induction p generalizing w with
  | zero => cases w <;> simp [partitions, restricted]
  | succ p ih =>
    cases w with
    | nil => simp [partitions, children]
    | cons i w =>
      simp only [partitions, List.mem_flatMap, children, List.mem_map, List.mem_range,
        List.cons.injEq, List.length_cons, Nat.succ.injEq, restricted, ih]
      constructor
      · rintro ⟨v, ⟨hv, hr⟩, j, hj, rfl, rfl⟩
        exact ⟨hv, Nat.le_of_lt_succ hj, hr⟩
      · rintro ⟨hw, hi, hr⟩
        exact ⟨w, ⟨hw, hr⟩, i, Nat.lt_succ_of_le hi, rfl, rfl⟩

theorem partitions_nodup (p : ℕ) : (partitions p).Nodup := by
  induction p with
  | zero => simp [partitions]
  | succ p ih =>
    rw [partitions, List.nodup_flatMap]
    refine ⟨fun w _ => List.nodup_range.map (fun _ _ h => (List.cons.inj h).1), ?_⟩
    refine ih.imp fun {_ _} h v h₁ h₂ => ?_
    rcases List.mem_map.mp h₁ with ⟨i, _, rfl⟩
    rcases List.mem_map.mp h₂ with ⟨j, _, hj⟩
    exact h (List.cons.inj hj).2.symm

theorem charge_list {α : Type} (xs : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
      (h a List.mem_cons_self)

theorem partitions_le (p : ℕ) : (partitions p).length ≤ p.factorial := by
  induction p with
  | zero => exact le_refl _
  | succ p ih =>
    rw [partitions, List.length_flatMap, Nat.factorial_succ, Nat.mul_comm]
    refine (charge_list _ _ (p + 1) ?_).trans (Nat.mul_le_mul_right _ ih)
    intro w hw
    obtain ⟨hl, hr⟩ := (mem_partitions p w).mp hw
    simp only [Function.comp_apply, children, List.length_map, List.length_range]
    exact Nat.succ_le_succ ((opened_le hr).trans_eq hl)

end DyadicRank.StoredBit
