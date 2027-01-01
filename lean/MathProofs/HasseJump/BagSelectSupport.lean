import MathProofs.HasseJump.BagSelectSweep

/-! # Positive rows with a unique weight at each stored key -/

namespace HasseJump.Frontier.Detour.Select.Mass
open Finset

variable {I A B C : Type}

def Packed (s : Table A) : Prop :=
  (∀ r ∈ s, 0 < r.2) ∧ Set.InjOn Prod.fst (↑s : Set (A × ℕ))

theorem collect_packed [DecidableEq A] {s : Finset I} {w : I → ℕ}
    (key : I → A) (pos : ∀ i ∈ s, 0 < w i) : Packed (collect s key w) := by
  constructor
  · intro r m
    obtain ⟨_,h,rfl⟩ := mem_image.mp m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (pos i hi).trans_le (single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hi,rfl⟩))
  intro r hr t ht eq
  obtain ⟨a,_,rfl⟩ := mem_image.mp hr
  obtain ⟨b,_,rfl⟩ := mem_image.mp ht
  change a = b at eq
  rw [eq]

theorem Packed.combine [DecidableEq C] {s : Table A} {t : Table B}
    (l : Packed s) (r : Packed t) (ok : A → B → Bool) (step : A → B → C) :
    Packed (combine s t ok step) := by
  apply collect_packed
  intro i hi
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hi).1
  exact Nat.mul_pos (l.1 _ a) (r.1 _ b)

end HasseJump.Frontier.Detour.Select.Mass

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset Mass Guide

variable {n : ℕ} {G : Graph n} {V A U C : Area n} {p : Query n} {t : GuideTree n}
    {s : Mass.Table (State n)}

theorem start_packed : Mass.Packed (start G A U C p) :=
  collect_packed _ (fun _ _ => by exact Nat.zero_lt_one)

theorem sweep_packed : Mass.Packed (sweep G U C p t) := by
  induction t with
  | tip => exact start_packed
  | fork A l r il ir => exact (start_packed.combine il _ _).combine ir _ _

theorem Counts.support (cs : Counts G V A U C p s) (pack : Mass.Packed s)
    {r : State n × ℕ} (m : r ∈ s) : ∃ z ∈ cube V, summary G V A U C p z = r.1 := by
  let f : State n → ℕ := fun x => if x = r.1 then 1 else 0
  have lo : 0 < eval s f := by
    have hr : 0 < r.2 * f r.1 := by simpa [f] using pack.1 r m
    exact hr.trans_le (single_le_sum (f := fun q => q.2 * f q.1) (fun _ _ => Nat.zero_le _) m)
  rw [cs f] at lo
  by_contra! miss
  have zero : (∑ z ∈ cube V, f (summary G V A U C p z)) = 0 :=
    sum_eq_zero fun z h => ite_eq_right (miss z h)
  exact (ne_of_gt lo) zero

end HasseJump.Frontier.Detour.Select.Colour
