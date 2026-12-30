import MathProofs.Erdos151.RamseyGrowBudget

/-! Dropping the first enlarged row relaxes the remaining pool and every
miss count. Thus the six-row exclusion also handles seven enlarged rows. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts

private theorem wider_pool {xs : List ℕ} {d t : ℕ} {small large : List Pick}
    (m : xs ∈ within d t small) (sub : ∀ x ∈ small, x ∈ large) :
    xs ∈ within d t large := by
  induction d generalizing xs t small large with
  | zero => simpa only [within] using m
  | succ d ih =>
    rw [within,List.mem_flatMap] at m ⊢
    obtain ⟨x,i,u⟩ := m
    refine ⟨x,sub x i,?_⟩
    split at u
    next ok =>
      obtain ⟨ys,j,rfl⟩ := List.mem_map.mp u
      simp only [ok,ite_true]
      refine List.mem_map.mpr ⟨ys,ih j ?_,rfl⟩
      intro y v
      obtain ⟨p,q⟩ := List.mem_filter.mp v
      exact List.mem_filter.mpr ⟨sub y p,q⟩
    exact (List.not_mem_nil u).elim

theorem grow_succ {g : List ℕ} {d t b : ℕ} (ok : survivors g 6 d t true = []) :
    survivors g 6 (d+1) b true = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro xs m
  unfold survivors at m
  obtain ⟨mem,pass⟩ := List.mem_filter.mp m
  rw [within,List.mem_flatMap] at mem
  obtain ⟨x,i,tail⟩ := mem
  split at tail
  · obtain ⟨ys,j,rfl⟩ := List.mem_map.mp tail
    suffices hit : ys ∈ survivors g 6 d (b-x.size) true by
      rw [grow_budget83 ok] at hit
      exact List.not_mem_nil hit
    unfold survivors
    refine List.mem_filter.mpr ⟨wider_pool j (fun _ u => (List.mem_filter.mp u).1),?_⟩
    unfold respects passes at pass ⊢
    apply List.all_eq_true.mpr
    intro z u
    have h := of_decide_eq_true (List.all_eq_true.mp pass z u)
    apply decide_eq_true
    rw [List.filter_cons] at h
    split at h
    · rw [List.length_cons] at h
      omega
    exact h
  exact (List.not_mem_nil tail).elim

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts
