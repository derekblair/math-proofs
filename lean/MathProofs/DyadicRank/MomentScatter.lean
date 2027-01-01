import MathProofs.DyadicRank.Bits
import MathProofs.DyadicRank.Packing

/-! A single addition to an indexed word bank. The bound on each
final bin suffices for an update, since all summands are natural. -/
namespace DyadicRank.MomentScatter
open Arena (Word narrow narrow_ok)
open Finset
variable {n : ℕ}

def total (g : Fin n → Fin n) (v : Fin n → ℕ) (i : Fin n) :=
  ∑ x ∈ univ.filter (fun x => g x = i), v x

theorem sum_total (g : Fin n → Fin n) (v : Fin n → ℕ) :
    (∑ i, total g v i) = ∑ x, v x := by
  have hm : ∀ x ∈ univ, g x ∈ univ := fun _ _ => mem_univ _
  unfold total
  rw [sum_fiberwise_of_maps_to hm]

theorem total_le (g : Fin n → Fin n) (v : Fin n → ℕ) (i : Fin n) :
    total g v i ≤ ∑ x, v x := by
  unfold total
  exact sum_le_sum_of_subset (subset_univ _)

abbrev Bank (n b : ℕ) := (Fin n → Word b) × ℕ

def push (b : ℕ) (g : Fin n → Fin n) (v : Fin n → ℕ) (s : Bank n b) (x : Fin n) : Bank n b :=
  let a := Bits.adc b (s.1 (g x)).val (v x) 0
  (Function.update s.1 (g x) (narrow b a.1),s.2+a.2)

theorem push_spec (b : ℕ) (g : Fin n → Fin n) (v : Fin n → ℕ) (s : Bank n b) (x : Fin n)
    (h : (s.1 (g x)).val + v x < 2^b) :
    (∀ i, ((push b g v s x).1 i).val = (s.1 i).val + (if g x = i then v x else 0)) ∧
      (push b g v s x).2 = s.2+b := by
  have he := Bits.adc_spec b _ (v x) 0 (s.1 (g x)).isLt (by omega) (by decide)
  refine ⟨?_,by simp only [push,he]⟩
  intro i
  simp only [push,he,Nat.add_zero]
  by_cases hi : i = g x
  · subst i
    rw [Function.update_self,ite_eq_left (Eq.refl (g x))]
    exact narrow_ok _ _ h
  · rw [Function.update_of_ne hi,ite_eq_right (Ne.symm hi),Nat.add_zero]

end DyadicRank.MomentScatter
