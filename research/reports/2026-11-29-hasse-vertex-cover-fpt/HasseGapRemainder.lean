import HasseDivisionUnion

/-! Equality of point sets determines the ordered maximal intervals
when there is at least one missing point between successive intervals.
This lets us check the entire residual list after filling selected
gaps, including the unchanged order of all unselected intervals. -/
namespace HasseCounting.Stack.Replay.Batch.Issued
variable {lo stop a b : ℕ} {xs ys : Ranges}

private theorem lower_bound (h : Spaced lo stop xs) {i : ℕ} (hit : Contains xs i) :
    lo ≤ i := by
  obtain ⟨_,mem,left,_⟩ := hit
  exact (h.bounds mem).1.trans left

private theorem head_spec (h : Spaced lo stop ((a,b) :: xs)) :
    Contains ((a,b) :: xs) a ∧ (∀ i, Contains ((a,b) :: xs) i → a ≤ i) ∧
    ¬ Contains ((a,b) :: xs) b := by
  rw [Spaced] at h
  refine ⟨(contains_cons _ _ _ _).mpr (.inl ⟨le_rfl,h.2.1⟩),?_,?_⟩
  · intro i hi
    rcases (contains_cons _ _ _ _).mp hi with head | tail
    · exact head.1
    · have late := lower_bound h.2.2.2 tail
      omega
  · intro hit
    rcases (contains_cons _ _ _ _).mp hit with head | tail
    · exact lt_irrefl _ head.2
    · exact Nat.not_succ_le_self _ (lower_bound h.2.2.2 tail)

theorem Spaced.eq_of_contains (hx : Spaced lo stop xs) (hy : Spaced lo stop ys)
    (eq : ∀ i, Contains xs i ↔ Contains ys i) : xs = ys := by
  induction xs generalizing lo ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons r ys =>
      obtain ⟨c,d⟩ := r
      have hit := (eq c).mpr (head_spec hy).1
      simp [Contains] at hit
  | cons r xs ih =>
    obtain ⟨a,b⟩ := r
    obtain ⟨start,first,miss⟩ := head_spec hx
    cases ys with
    | nil =>
      have hit := (eq a).mp start
      simp [Contains] at hit
    | cons s ys =>
      obtain ⟨c,d⟩ := s
      obtain ⟨other,least,absent⟩ := head_spec hy
      have same := Nat.le_antisymm (first c ((eq c).mpr other)) (least a ((eq a).mp start))
      subst c
      rw [Spaced] at hx hy
      have finish : b = d := by
        rcases lt_trichotomy b d with lt | e | gt
        · exact (miss ((eq b).mpr ((contains_cons _ _ _ _).mpr (.inl ⟨hx.2.1.le,lt⟩)))).elim
        · exact e
        · exact (absent ((eq d).mp ((contains_cons _ _ _ _).mpr (.inl ⟨hy.2.1.le,gt⟩)))).elim
      subst d
      refine congrArg (List.cons (a,b)) (ih (lo := b+1) (ys := ys) hx.2.2.2 hy.2.2.2 ?_)
      intro i
      by_cases before : i < b
      · exact iff_of_false (fun h => by have := lower_bound hx.2.2.2 h; omega)
          (fun h => by have := lower_bound hy.2.2.2 h; omega)
      · simpa only [contains_cons,before,and_false,false_or] using eq i

theorem gaps_deferred {prior total : ℕ} (old : count stop xs = some prior)
    (now : count stop (xs ++ ys) = some total) (take : ℕ × ℕ → Bool)
    (exactly : ∀ i, Contains ((gaps stop xs).filter take) i ↔ Contains ys i) :
    gaps stop (xs ++ ys) = (gaps stop xs).filter (fun r => !take r) := by
  obtain ⟨space,prev⟩ := gaps_exact old
  obtain ⟨sorted,next⟩ := gaps_exact now
  apply sorted.eq_of_contains (space.select _)
  intro i
  rw [next,contains_append,space.deferred,prev,exactly,not_or,and_assoc]

end HasseCounting.Stack.Replay.Batch.Issued

namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
open Replay.Batch.Issued

def chosen (n : ℕ) (r : ℕ × ℕ) : Bool :=
  (List.range n).any fun k => decide (r = (left k,right k))

theorem remaining {stop prior n : ℕ} {xs : Ranges}
    (le : n ≤ 49) (old : count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (holes : ∀ k < n, (left k,right k) ∈ gaps stop xs) :
    gaps stop (xs ++ windows n) = (gaps stop xs).filter (fun r => !chosen n r) := by
  apply gaps_deferred old (gain le old valid holes) (chosen n)
  intro i
  rw [inside le]
  constructor
  · rintro ⟨r,mem,hit⟩
    have yes := (List.mem_filter.mp mem).2
    simp only [chosen,List.any_eq_true,List.mem_range,decide_eq_true_eq] at yes
    obtain ⟨k,lt,rfl⟩ := yes
    exact ⟨k,lt,hit⟩
  · rintro ⟨k,lt,hit⟩
    refine ⟨_,List.mem_filter.mpr ⟨holes k lt,?_⟩,hit⟩
    simp only [chosen,List.any_eq_true,List.mem_range,decide_eq_true_eq]
    exact ⟨k,lt,rfl⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
