import HasseOrderLoop

/-! The controller enters its consumer once per compatible order.
Every core has such an order, including the empty core. -/
namespace HasseCounting.Stack.Loop
open HasseVertexCoverFPT

/-- Count the successful rounds of the tuple sweep, including each order once. -/
theorem visits_eq (I : Input) :
    (∑ j ∈ Finset.range (rounds I), if valid I j then 1 else 0 : ℕ) =
      (Exec.candidates I).card := by
  simpa only [valid_iff, tuple, rounds, Exec.candidates, Finset.sum_const, smul_eq_mul, mul_one]
    using Odometer.sum_orders (Exec.core I) (Odometer.core_nodup I) (fun _ => (1 : ℕ))

/-- Insert before the first strict successor. Transitivity rules out a
predecessor of the inserted element anywhere after that successor. -/
private theorem insert_ordered {V : Type} [PartialOrder V] (x : V) {ys : List V}
    (h : ys.Pairwise (fun a b => ¬ b < a)) :
    ∃ zs, List.Perm zs (x :: ys) ∧ zs.Pairwise (fun a b => ¬ b < a) := by
  induction ys with
  | nil => exact ⟨[x], List.Perm.refl _, by simp⟩
  | cons y ys ih =>
    have hy := List.pairwise_cons.mp h
    by_cases hxy : x < y
    · refine ⟨x :: y :: ys, List.Perm.refl _, List.pairwise_cons.mpr ⟨?_, h⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact lt_asymm hxy
      · exact fun hzx => hy.1 z hz (lt_trans hzx hxy)
    · obtain ⟨zs, perm, ok⟩ := ih hy.2
      refine ⟨y :: zs, (perm.cons y).trans (.swap _ _ _), List.pairwise_cons.mpr ⟨?_, ok⟩⟩
      intro z hz
      rcases List.mem_cons.mp (perm.mem_iff.mp hz) with rfl | hz
      · exact hxy
      · exact hy.1 z hz

private theorem ordered_perm {V : Type} [PartialOrder V] (xs : List V) :
    ∃ ys, List.Perm ys xs ∧ ys.Pairwise (fun a b => ¬ b < a) := by
  induction xs with
  | nil => exact ⟨[], List.Perm.refl _, by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, perm, ok⟩ := ih
    obtain ⟨zs, step, hz⟩ := insert_ordered x ok
    exact ⟨zs, step.trans (perm.cons x), hz⟩

/-- At least one order reaches the consumer on every input. -/
theorem visits_pos (I : Input) : 0 < (Exec.candidates I).card := by
  obtain ⟨ys, perm, ok⟩ := ordered_perm (Exec.core I)
  refine Finset.card_pos.mpr ⟨ys, ?_⟩
  rw [Exec.candidates, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  exact ⟨perm, ok⟩

end HasseCounting.Stack.Loop
