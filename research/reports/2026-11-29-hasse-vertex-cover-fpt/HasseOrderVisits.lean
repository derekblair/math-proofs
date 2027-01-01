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
    (h : ys.Pairwise (fun a b => ¬ b < a)) (keep : V → Bool) (skip : keep x = false) :
    ∃ zs, List.Perm zs (x :: ys) ∧ zs.Pairwise (fun a b => ¬ b < a) ∧
      zs.filter keep = ys.filter keep := by
  induction ys with
  | nil => exact ⟨[x], List.Perm.refl _, by simp [skip]⟩
  | cons y ys ih =>
    have hy := List.pairwise_cons.mp h
    by_cases hxy : x < y
    · refine ⟨x :: y :: ys, List.Perm.refl _, List.pairwise_cons.mpr ⟨?_, h⟩,
        by simp [skip]⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact lt_asymm hxy
      · exact fun hzx => hy.1 z hz (lt_trans hzx hxy)
    · obtain ⟨zs, perm, ok, same⟩ := ih hy.2
      refine ⟨y :: zs, (perm.cons y).trans (.swap _ _ _), List.pairwise_cons.mpr ⟨?_, ok⟩,
        by simp only [List.filter_cons, same]⟩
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
    obtain ⟨zs, step, hz, _⟩ := insert_ordered x ok (fun _ => false) rfl
    exact ⟨zs, step.trans (perm.cons x), hz⟩

/-- At least one order reaches the consumer on every input. -/
theorem visits_pos (I : Input) : 0 < (Exec.candidates I).card := by
  obtain ⟨ys, perm, ok⟩ := ordered_perm (Exec.core I)
  refine Finset.card_pos.mpr ⟨ys, ?_⟩
  rw [Exec.candidates, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  exact ⟨perm, ok⟩

open HasseFixedCoreCount

/-- Extend any prescribed compatible subsequence. Inserting a missing
label preserves the projection onto the initial list at every step. -/
theorem fixedExt_nonempty {V : Type} [PartialOrder V] [DecidableEq V] [Fintype V]
    (c : List V) (nd : c.Nodup) (ok : c.Pairwise (fun a b => ¬ b < a)) :
    Nonempty (FixedExt c) := by
  let keep := fun (x : V) => decide (x ∈ Core c)
  have build (xs : List V) : ∃ ys : List V, ys.Nodup ∧ (∀ x ∈ xs, x ∈ ys) ∧
      ys.Pairwise (fun a b => ¬ b < a) ∧ ys.filter keep = c := by
    induction xs with
    | nil =>
      exact ⟨c, nd, by simp, ok, List.filter_eq_self.mpr (fun x hx =>
        decide_eq_true (show x ∈ Core c from hx))⟩
    | cons x xs ih =>
      obtain ⟨ys, fresh, allMem, ordered, proj⟩ := ih
      by_cases hit : x ∈ ys
      · refine ⟨ys, fresh, ?_, ordered, proj⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hit
        · exact allMem _ hz
      · have skip : keep x = false := by
          apply decide_eq_false
          intro hx
          have mem : x ∈ ys.filter keep := by rw [proj]; exact hx
          exact hit (List.mem_filter.mp mem).1
        obtain ⟨zs, perm, sorted, same⟩ := insert_ordered x ordered keep skip
        refine ⟨zs, perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hit, fresh⟩), ?_,
          sorted, same.trans proj⟩
        intro z hz
        exact perm.mem_iff.mpr (List.mem_cons.mpr
          ((List.mem_cons.mp hz).imp id (allMem z)))
  obtain ⟨ys, fresh, allMem, ordered, proj⟩ := build Finset.univ.toList
  exact ⟨⟨ys, fresh, fun x => allMem x (by simp), ordered, proj⟩⟩

theorem fixedExt_pos {V : Type} [PartialOrder V] [DecidableEq V] [Fintype V]
    (c : List V) (nd : c.Nodup) (ok : c.Pairwise (fun a b => ¬ b < a)) :
    0 < Nat.card (FixedExt c) := by
  classical
  let forget : FixedExt c → Extensions V := fun x =>
    ⟨x.val, x.property.1, x.property.2.1, x.property.2.2.1⟩
  let : Finite (FixedExt c) := Finite.of_injective forget
    (fun _ _ eq => Subtype.ext (congrArg (fun e : Extensions V => e.val) eq))
  let : Nonempty (FixedExt c) := fixedExt_nonempty c nd ok
  exact Nat.card_pos

end HasseCounting.Stack.Loop
