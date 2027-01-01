import HasseMissingRanges

/-! Select any subfamily of the gaps. No position in the selected
family can also lie in the deferred family. -/
namespace HasseCounting.Stack.Replay.Batch.Issued

variable {lo stop : ℕ} {xs : Ranges}

theorem Spaced.bounds (h : Spaced lo stop xs) {r : ℕ × ℕ} (mem : r ∈ xs) :
    lo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ stop := by
  induction xs generalizing lo with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Spaced] at h
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨h.1,h.2.1,h.2.2.1⟩
    · have later := ih (lo := b+1) h.2.2.2 tail
      exact ⟨by omega,later.2⟩

theorem Spaced.unique (h : Spaced lo stop xs) {i : ℕ} {r s : ℕ × ℕ}
    (hr : r ∈ xs) (hs : s ∈ xs) (ar : r.1 ≤ i) (br : i < r.2)
    (as' : s.1 ≤ i) (bs : i < s.2) : r = s := by
  induction xs generalizing lo with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Spaced] at h
    rcases List.mem_cons.mp hr with rfl | tr
    · rcases List.mem_cons.mp hs with rfl | ts
      · rfl
      · have low := (h.2.2.2.bounds ts).1
        change i < b at br
        omega
    · rcases List.mem_cons.mp hs with rfl | ts
      · have low := (h.2.2.2.bounds tr).1
        change i < b at bs
        omega
      · exact ih (lo := b+1) h.2.2.2 tr ts

theorem Spaced.select (h : Spaced lo stop xs) (f : ℕ × ℕ → Bool) :
    Spaced lo stop (xs.filter f) := by
  induction xs generalizing lo with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Spaced] at h
    have tail := ih (lo := b+1) h.2.2.2
    rw [List.filter_cons]
    split
    · exact ⟨h.1,h.2.1,h.2.2.1,tail⟩
    · exact tail.weaken (by omega)

theorem Spaced.deferred (h : Spaced lo stop xs) (f : ℕ × ℕ → Bool) (i : ℕ) :
    Contains (xs.filter fun r => !f r) i ↔ Contains xs i ∧ ¬ Contains (xs.filter f) i := by
  constructor
  · rintro ⟨r,hr,ar,br⟩
    obtain ⟨mem,skip⟩ := List.mem_filter.mp hr
    refine ⟨⟨r,mem,ar,br⟩,?_⟩
    rintro ⟨s,hs,as',bs⟩
    obtain ⟨other,hit⟩ := List.mem_filter.mp hs
    have eq := h.unique mem other ar br as' bs
    subst s
    simp [hit] at skip
  · rintro ⟨⟨r,hr,ar,br⟩,miss⟩
    refine ⟨r,List.mem_filter.mpr ⟨hr,?_⟩,ar,br⟩
    cases e : f r with
    | false => rfl
    | true => exact (miss ⟨r,List.mem_filter.mpr ⟨hr,e⟩,ar,br⟩).elim

def short (cap : ℕ) (r : ℕ × ℕ) := decide (r.2-r.1 ≤ cap)

theorem Spaced.all_short (h : Spaced lo stop xs) {cap : ℕ} (enough : stop ≤ cap) :
    xs.filter (short cap) = xs := by
  induction xs generalizing lo with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Spaced] at h
    have yes : short cap (a,b) = true :=
      decide_eq_true ((Nat.sub_le b a).trans (h.2.2.1.trans enough))
    rw [List.filter_cons,ite_eq_left yes,ih (lo := b+1) h.2.2.2]

end HasseCounting.Stack.Replay.Batch.Issued
