import MathProofs.DyadicRank.MomentOrbitTable
import MathProofs.DyadicRank.MomentWidthBasic

/-! Among n+1 positions two labels coincide. Shortening at that
collision places every reachable label in the first n positions. -/
namespace DyadicRank.Sieve.Pinned
open Batch (bits)
variable {n : ℕ}

theorem jump_collision (f : Fin n → Fin n) (x : Fin n) :
    ∃ i j : ℕ, i < j ∧ j ≤ n ∧ f^[i] x = f^[j] x := by
  by_contra h
  let a : Fin (n+1) → Fin n := fun i => f^[i.val] x
  have ha : Function.Injective a := by
    intro i j he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact (h ⟨_,_,hl,Nat.le_of_lt_succ j.isLt,he⟩).elim
    · exact hl
    · exact (h ⟨_,_,hl,Nat.le_of_lt_succ i.isLt,he.symm⟩).elim
  have hb := Fintype.card_le_of_injective a ha
  rw [Fintype.card_fin,Fintype.card_fin] at hb
  exact (Nat.not_succ_le_self n) hb

def leastImage (f : Fin n → Fin n) (x : Fin n) := (jumps f (bits n) x).2

theorem leastImage_le (f : Fin n → Fin n) (x : Fin n) (k : ℕ) :
    leastImage f x ≤ f^[k] x := by
  obtain ⟨i,j,hij,hj,he⟩ := jump_collision f x
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < n
    · exact jumps_le f _ x k (hk.trans (Batch.lt_two_pow n))
    · have ha := ih (k-j+i) (by omega)
      rw [Function.iterate_add_apply,he,← Function.iterate_add_apply,
        Nat.sub_add_cancel (show j ≤ k by omega)] at ha
      exact ha

theorem leastImage_fixed (f : Fin n → Fin n) (x : Fin n) :
    leastImage f (leastImage f x) = leastImage f x := by
  refine le_antisymm (leastImage_le f (leastImage f x) 0) ?_
  obtain ⟨i,hi⟩ : ∃ i : ℕ, leastImage f x = f^[i] x := jumps_hit f _ _
  obtain ⟨j,hj⟩ : ∃ j : ℕ, leastImage f (leastImage f x) = f^[j] (leastImage f x) :=
    jumps_hit f _ _
  rw [hj]
  have ha := leastImage_le f x (j+i)
  rw [Function.iterate_add_apply,← hi] at ha
  exact ha

end DyadicRank.Sieve.Pinned
