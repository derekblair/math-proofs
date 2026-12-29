import HasseGapBorders

/-! Test a candidate maximal gap against unsorted windows. Work per
window is independent of its duration and of the size of the gap. -/
namespace HasseCounting.Stack.Replay.Batch.Issued
variable {stop prior a b : ℕ} {xs : Ranges}

def touches (xs : Ranges) (i : ℕ) :=
  xs.any fun r => decide (r.1 ≤ i ∧ i < r.2)

def avoids (xs : Ranges) (a b : ℕ) :=
  xs.all fun r => decide (r.2 ≤ r.1 ∨ r.2 ≤ a ∨ b ≤ r.1)

def bracketed (stop : ℕ) (xs : Ranges) (a b : ℕ) :=
  decide (a < b) && (decide (b ≤ stop) &&
    ((decide (a = 0) || touches xs (a-1)) &&
      ((decide (b = stop) || touches xs b) && avoids xs a b)))

theorem touches_iff (i : ℕ) : touches xs i = true ↔ Contains xs i := by
  simp only [touches,List.any_eq_true,decide_eq_true_eq,Contains]

theorem avoids_iff (pos : a < b) :
    avoids xs a b = true ↔ ∀ i, a ≤ i → i < b → ¬ Contains xs i := by
  simp only [avoids,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro test i l u ⟨r,mem,lo,hi⟩
    have := test r mem
    omega
  · intro miss r mem
    by_contra overlap
    exact miss (max a r.1) (le_max_left _ _) (by omega)
      ⟨r,mem,le_max_right _ _,by omega⟩

theorem bracketed_iff (ok : count stop xs = some prior) :
    bracketed stop xs a b = true ↔ (a,b) ∈ gaps stop xs := by
  rw [gap_iff ok]
  simp only [bracketed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,touches_iff]
  by_cases pos : a < b
  · rw [avoids_iff pos]
  · simp [pos]

end HasseCounting.Stack.Replay.Batch.Issued
