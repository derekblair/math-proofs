import MathProofs.Erdos151.RamseyBudgetRows

/-! A maximal row costs zero. A failed search with all rows
enlarged therefore excludes the same extension at every budget. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts

private theorem within_zero (d : ℕ) (pool : List Pick) (t b : ℕ)
    (zero : ∀ x ∈ pool, x.size = 0) : within d t pool = within d b pool := by
  induction d generalizing pool t b with
  | zero => rfl
  | succ d ih =>
    rw [within,within]
    apply List.flatMap_congr
    intro x i
    simp only [zero x i,Nat.mul_zero,Nat.zero_le,ite_true,Nat.sub_zero]
    rw [ih (pool.filter (follows x)) t b (fun y m => zero y (List.mem_filter.mp m).1)]

theorem grow_budget83 {g : List ℕ} {d t b : ℕ} (ok : survivors g 6 d t true = []) :
    survivors g 6 d b true = [] := by
  let pool := (choices g true).map (charged g 6 true)
  have zero (x) (i : x ∈ pool) : x.size = 0 := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
    rfl
  unfold survivors at ok ⊢
  rw [within_zero d pool b t zero]
  exact ok

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts
