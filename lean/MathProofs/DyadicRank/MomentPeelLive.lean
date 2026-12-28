import MathProofs.DyadicRank.MomentPeelMaximum

/-! Use the pair only if each side has at least one nonempty
row. On a closed input the remaining side otherwise equals the
original input, even as a family of lists with repetitions. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentIsland (Closed test part)
open Route (Input)
variable {n : ℕ} {N : Input n} {f : Fin n → Bool}

def live (N : Input n) (f : Fin n → Bool) (b : Bool) :=
  (List.finRange n).any fun x => decide (f x = b) && decide (N x ≠ [])

def both (N : Input n) (f : Fin n → Bool) :=
  test N f && (live N f false && live N f true)

theorem live_iff (N : Input n) (f : Fin n → Bool) (b : Bool) :
    live N f b = true ↔ ∃ x, f x = b ∧ N x ≠ [] := by
  simp only [live,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq]

theorem both_iff (N : Input n) (f : Fin n → Bool) :
    both N f = true ↔ Closed N f ∧ live N f false = true ∧ live N f true = true := by
  simp only [both,Bool.and_eq_true,MomentIsland.test_iff]

theorem idle (b : Bool) (h : ¬ live N f b = true) : part N f (!b) = N := by
  funext x
  by_cases e : f x = b
  · have hz : N x = [] := by
      by_contra hx
      exact h ((live_iff N f b).mpr ⟨x,e,hx⟩)
    simp [part,hz]
  · have ht : f x = (!b) := by revert e; cases f x <;> cases b <;> simp
    rw [part,ite_eq_left ht]

theorem unsplit (hc : Closed N f) (h : ¬ both N f = true) :
    part N f false = N ∨ part N f true = N := by
  by_cases hl : live N f false = true
  · exact Or.inl (idle true (fun hr => h ((both_iff N f).mpr ⟨hc,hl,hr⟩)))
  · exact Or.inr (idle false hl)

end DyadicRank.MomentPeel
