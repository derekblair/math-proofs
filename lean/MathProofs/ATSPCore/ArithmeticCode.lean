import MathProofs.ATSPCore.Tagged

/-! Executable program constructors for every width. All data in the
two instruction lists are computed before either input word is supplied. -/
namespace ATSPCore.Emit
open Circuit
variable {I O : Type} {b k n m : ℕ}

def lanes (b : ℕ) : List (Lane b) := none :: (List.finRange (b+1)).map some

lemma covered (i : Lane b) : i ∈ lanes b := by
  cases i <;> simp [lanes]

lemma lane_count (b : ℕ) : (lanes b).length = b+2 := by simp [lanes]

def plus (b : ℕ) := assemble (total b) (lanes b)
def least (b : ℕ) := assemble (minimum b) (lanes b)

theorem plus_count (b : ℕ) : (plus b).ops.length ≤ scalarGates b := by
  have e : Safe b none := safe_zero b
  apply (count (f := total b) (lanes b) fun i => (total_ok e e i).2).trans
  rw [lane_count]
  exact Nat.mul_le_mul_left _ (le_max_right ..)

theorem least_count (b : ℕ) : (least b).ops.length ≤ scalarGates b := by
  have e : Safe b none := safe_zero b
  apply (count (f := minimum b) (lanes b) fun i => (minimum_ok e e i).2).trans
  rw [lane_count]
  exact Nat.mul_le_mul_left _ (le_max_left ..)

theorem plus_correct (b : ℕ) : Performs (plus b) Word.combine := by
  intro a d ha hd
  rw [applyNet,fire_exact]
  exact funext fun i => (run _ _ covered _ i).trans (total_ok ha hd i).1

theorem least_correct (b : ℕ) : Performs (least b) Word.better := by
  intro a d ha hd
  rw [applyNet,fire_exact]
  exact funext fun i => (run _ _ covered _ i).trans (minimum_ok ha hd i).1

def arithmetic (b : ℕ) : Arithmetic b :=
  ⟨plus b,least b,plus_count b,least_count b,plus_correct b,least_correct b⟩

end ATSPCore.Emit
