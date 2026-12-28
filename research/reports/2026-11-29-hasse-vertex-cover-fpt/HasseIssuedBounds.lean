import HasseMissingRanges

/-! Only the endpoint bounds are needed to validate a schedule. The
counter sorts by the left endpoint, including in the presence of ties.
This lets us count a large family without reducing its sorted list. -/
namespace HasseCounting.Stack.Replay.Batch.Issued

theorem contains_append (xs ys : Ranges) (i : ℕ) :
    Contains (xs ++ ys) i ↔ Contains xs i ∨ Contains ys i := by
  constructor
  · rintro ⟨r,h,left,right⟩
    rcases List.mem_append.mp h with a | b
    · exact Or.inl ⟨r,a,left,right⟩
    · exact Or.inr ⟨r,b,left,right⟩
  · rintro (⟨r,h,left,right⟩ | ⟨r,h,left,right⟩)
    · exact ⟨r,List.mem_append.mpr (.inl h),left,right⟩
    · exact ⟨r,List.mem_append.mpr (.inr h),left,right⟩

private def earlier (r s : ℕ × ℕ) := decide (r.1 ≤ s.1)

private theorem sweep_bounded {limit : ℕ} {xs : Ranges}
    (sorted : xs.Pairwise (fun r s => earlier r s = true))
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ limit)
    (lo hi total : ℕ) (left : ∀ r ∈ xs, lo ≤ r.1) :
    ∃ n, sweep limit xs lo hi total = some n := by
  induction xs generalizing lo hi total with
  | nil => exact ⟨total,rfl⟩
  | cons r xs ih =>
    obtain ⟨a,b⟩ := r
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    have step : lo ≤ a ∧ a ≤ b ∧ b ≤ limit :=
      ⟨left _ List.mem_cons_self,valid _ List.mem_cons_self⟩
    have next (s : ℕ × ℕ) (h : s ∈ xs) : a ≤ s.1 := by
      have le := first s h
      simpa only [earlier,decide_eq_true_eq] using le
    obtain ⟨n,ok⟩ := ih (lo := a) (hi := max hi b) (total := total + (b - max hi a))
      tail (fun s h => valid s (List.mem_cons_of_mem _ h)) next
    exact ⟨n,by rw [sweep,ite_eq_left step,ok]⟩

theorem count_bounded {limit : ℕ} {xs : Ranges}
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ limit) :
    ∃ n, count limit xs = some n := by
  have sorted : (xs.mergeSort earlier).Pairwise (fun a b => earlier a b = true) := by
    apply List.pairwise_mergeSort (le := earlier)
    · intro a b c h g
      simp only [earlier,decide_eq_true_eq] at h g ⊢
      exact h.trans g
    · intro a b
      simp only [earlier,Bool.or_eq_true,decide_eq_true_eq]
      exact le_total _ _
  exact sweep_bounded (limit := limit) sorted (fun r h => valid r (List.mem_mergeSort.mp h))
    0 0 0 (fun _ _ => Nat.zero_le _)

/-- A possibly empty interval is the entire complement. This statement
counts distinct positions, even for overlapping or repeated intervals. -/
theorem count_without {limit a b : ℕ} {xs : Ranges}
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ limit)
    (outside : ∀ i, i < limit ∧ ¬ Contains xs i ↔ a ≤ i ∧ i < b) :
    count limit xs = some (limit-(b-a)) ∧
      ∀ i, Contains (gaps limit xs) i ↔ a ≤ i ∧ i < b := by
  obtain ⟨n,ok⟩ := count_bounded valid
  obtain ⟨s,bound,size,inside⟩ := count_exact ok
  have disjoint : Disjoint s (Finset.Ico a b) := by
    rw [Finset.disjoint_left]
    intro i hs hg
    exact ((outside i).mpr (Finset.mem_Ico.mp hg)).2 ((inside i).mp hs)
  have both : s ∪ Finset.Ico a b = Finset.range limit := by
    ext i
    rw [Finset.mem_union,Finset.mem_Ico,← outside,Finset.mem_range]
    constructor
    · rintro (h | h)
      · exact Finset.mem_range.mp (bound h)
      · exact h.1
    · intro h
      by_cases hit : i ∈ s
      · exact Or.inl hit
      · exact Or.inr ⟨h,fun mem => hit ((inside i).mpr mem)⟩
  have sum := congrArg Finset.card both
  rw [Finset.card_union_of_disjoint disjoint,size,Nat.card_Ico,Finset.card_range] at sum
  exact ⟨ok.trans (congrArg some (by omega)),fun i => ((gaps_exact ok).2 i).trans (outside i)⟩

theorem gaps_none {limit : ℕ} {xs : Ranges} (ok : count limit xs = some limit) :
    gaps limit xs = [] := by
  obtain ⟨space,mem⟩ := gaps_exact ok
  cases h : gaps limit xs with
  | nil => rfl
  | cons r ys =>
    obtain ⟨a,b⟩ := r
    rw [h,Spaced] at space
    have missing : Contains (gaps limit xs) a := by
      rw [h]
      exact ⟨(a,b),List.mem_cons_self,le_rfl,space.2.1⟩
    obtain ⟨lt,bad⟩ := (mem a).mp missing
    exact (bad ((count_full ok).mp rfl a lt)).elim

end HasseCounting.Stack.Replay.Batch.Issued
