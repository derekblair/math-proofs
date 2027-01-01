import MathProofs.DyadicRank.ElasticMixed

/-! No hidden duplicate keys. Sum actual array sizes over the
directory, counting each graph order's own maximum exactly once. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
variable {d : Directory} {n c : ℕ} {b : Slab.Bank}

theorem keys_omit (d : Directory) (n : ℕ) :
    (omitKey n d).map Prod.fst = (d.map Prod.fst).filter (· != n) := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    by_cases h : x.1 = n <;> simpa [omitKey,h] using ih

theorem keys_save (h : (d.map Prod.fst).Nodup) (s : Store (pageWidth n)) :
    ((save d n s).map Prod.fst).Nodup := by
  have ht : ((omitKey n d).map Prod.fst).Nodup := by rw [keys_omit]; exact h.filter _
  have hn : n ∉ (omitKey n d).map Prod.fst := by simp [keys_omit]
  by_cases he : s.count = 0 ∧ s.bits = #[]
  · rw [save,ite_eq_left he]
    exact ht
  · rw [save,ite_eq_right he]
    exact List.nodup_cons.mpr ⟨hn,ht⟩

theorem keys_mixed (h : (d.map Prod.fst).Nodup) (xs : List Event) :
    ((mixed d xs).map Prod.fst).Nodup := by
  induction xs generalizing d with
  | nil => exact h
  | cons e xs ih =>
    have ht : ((dispatch d e).map Prod.fst).Nodup :=
      keys_save h (step (lookup e.order d) e.op)
    exact ih ht

theorem lookup_mem (h : (d.map Prod.fst).Nodup) (he : (n,c,b) ∈ d) :
    lookup n d = ⟨c,b⟩ := by
  induction d with
  | nil => simp at he
  | cons x d ih =>
    obtain ⟨k,j,a⟩ := x
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp (show (k :: d.map Prod.fst).Nodup from h)
    rcases List.mem_cons.mp he with eq | hm
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      rw [lookup,ite_eq_left rfl]
    · have hk : k ≠ n := fun e => hn (List.mem_map.mpr ⟨(n,c,b),hm,e.symm⟩)
      rw [lookup,ite_eq_right hk]
      exact ih ht hm

set_option maxHeartbeats 800000 in
theorem mixed_space (xs : List Event) :
    let r := mixed [] xs
    (r.map fun x => x.2.2.size).sum =
      (r.map fun x => peak (empty (pageWidth x.1)) (project x.1 xs) * (pageBits x.1+1)).sum := by
  have h := keys_mixed (d := []) (by simp) xs
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  obtain ⟨n,c,b⟩ := x
  have he := (mixed_size xs n).2
  rw [lookup_mem h hx] at he
  exact he

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
