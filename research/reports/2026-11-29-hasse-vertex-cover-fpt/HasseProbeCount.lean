import HasseGapRemainder

/-! The first-probe tests split a gap across 32 slices, but remove
just one maximal interval per sample. Count intervals independently
of the total number of positions in those intervals. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
open Replay.Batch.Issued

private theorem unique_ranges {lo stop : ℕ} {xs : Ranges}
    (order : Spaced lo stop xs) : xs.Nodup := by
  induction xs generalizing lo with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Spaced] at order
    refine List.nodup_cons.mpr ⟨?_,ih order.2.2.2⟩
    intro mem
    have late : b+1 ≤ a := (order.2.2.2.bounds mem).1
    omega

private theorem injective : Function.Injective (fun k => (left k,right k)) := by
  intro j k eq
  have same : left j = left k := (Prod.mk.inj eq).1
  unfold left at same
  have mul := Nat.add_left_cancel (Nat.add_right_cancel same)
  have pos : 0 < width := by decide
  exact Nat.mul_left_cancel (by decide : 0 < 4)
    (Nat.mul_right_cancel pos (Nat.mul_right_cancel pos mul))

private theorem lengths (p : ℕ × ℕ → Bool) (xs : Ranges) :
    (xs.filter fun r => !p r).length + (xs.filter p).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    cases test : p r <;> simp [List.filter_cons,test] <;> omega

/-- Count the retained intervals for any selection specified by a
distinct list. The list itself need not follow chronological order. -/
theorem filtered_length {stop : ℕ} {xs ys : Ranges} (order : Spaced 0 stop xs)
    (nd : ys.Nodup) (take : ℕ × ℕ → Bool) (eq : ∀ r, r ∈ xs.filter take ↔ r ∈ ys) :
    (xs.filter fun r => !take r).length + ys.length = xs.length := by
  have kept := (unique_ranges order).filter take
  have size : (xs.filter take).length = ys.length := Nat.le_antisymm
    (kept.length_le_of_subset fun {r} h => (eq r).mp h)
    (nd.length_le_of_subset fun {r} h => (eq r).mpr h)
  rw [← size,lengths]

theorem remaining_length {stop prior n : ℕ} {xs : Ranges}
    (le : n ≤ 49) (old : count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (holes : ∀ k < n, (left k,right k) ∈ gaps stop xs) :
    (gaps stop (xs ++ windows n)).length + n = (gaps stop xs).length := by
  let taken := (gaps stop xs).filter (chosen n)
  let expected := (List.range n).map fun k => (left k,right k)
  have matchAt (r : ℕ × ℕ) : r ∈ taken ↔ r ∈ expected := by
    simp only [taken,expected,List.mem_filter,chosen,List.any_eq_true,decide_eq_true_eq,
      List.mem_map,List.mem_range]
    constructor
    · rintro ⟨_,k,lt,eq⟩
      exact ⟨k,lt,eq.symm⟩
    · rintro ⟨k,lt,rfl⟩
      exact ⟨holes k lt,k,lt,rfl⟩
  have nd : taken.Nodup := (unique_ranges (gaps_exact old).1).filter _
  have de : expected.Nodup := (List.nodup_map_iff injective).mpr List.nodup_range
  have size : taken.length = expected.length := Nat.le_antisymm
    (nd.length_le_of_subset fun {r} h => (matchAt r).mp h)
    (de.length_le_of_subset fun {r} h => (matchAt r).mpr h)
  unfold expected at size
  rw [List.length_map,List.length_range] at size
  rw [remaining le old valid holes]
  exact (congrArg (fun m => ((gaps stop xs).filter fun r => !chosen n r).length + m)
    size.symm).trans (lengths (chosen n) _)

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
