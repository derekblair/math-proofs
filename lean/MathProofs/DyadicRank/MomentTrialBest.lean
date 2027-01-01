import MathProofs.DyadicRank.MomentTrial

/-! Visit the unsplit choice first, then thresholds in increasing
order. The strict test retains the earliest minimizer. -/
noncomputable section
namespace DyadicRank.MomentTrial
variable {n : ℕ}

def choose (a b : Bid n) := if b.2 < a.2 then b else a

theorem choose_value (a b : Bid n) : (choose a b).2 = min a.2 b.2 := by
  unfold choose
  split <;> omega

def best (cost : Colour n → ℕ) (f : ℕ → Colour n) : ℕ → Bid n
  | 0 => ((fun _ => false),cost (fun _ => false))
  | k+1 => choose (best cost f k) (f k,cost (f k))

theorem actual (cost : Colour n → ℕ) (f : ℕ → Colour n) (k : ℕ) :
    (best cost f k).2 = cost (best cost f k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [best,choose]
    split
    · rfl
    · exact ih

theorem baseline (cost : Colour n → ℕ) (f : ℕ → Colour n) (k : ℕ) :
    (best cost f k).2 ≤ cost (fun _ => false) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [best,choose_value]
    exact (min_le_left _ _).trans ih

theorem tested (cost : Colour n → ℕ) (f : ℕ → Colour n) {j k : ℕ} (hj : j < k) :
    (best cost f k).2 ≤ cost (f j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [best,choose_value]
    by_cases he : j = k
    · subst j; exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (by omega))

theorem ties (cost : Colour n → ℕ) (f : ℕ → Colour n) (k : ℕ)
    (h : cost (fun _ => false) ≤ (best cost f k).2) :
    (best cost f k).1 = (fun _ => false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [best,choose_value] at h
    have hl := h.trans (min_le_left _ _)
    have hr := h.trans (min_le_right _ _)
    have hx := (baseline cost f k).trans hr
    rw [best,choose,ite_eq_right (not_lt.mpr hx)]
    exact ih hl

end DyadicRank.MomentTrial
