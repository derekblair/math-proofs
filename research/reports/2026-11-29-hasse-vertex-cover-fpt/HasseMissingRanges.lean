import HasseIssuedRanges

/-! Compute the maximal gaps in a validated union of observation
windows. Empty windows must neither add a position nor split a gap.
The output and the running accumulator contain endpoints only. -/
namespace HasseCounting.Stack.Replay.Batch.Issued

/-- Positive intervals in chronological order with at least one
position between consecutive intervals. -/
def Spaced (lo limit : ℕ) : Ranges → Prop
  | [] => True
  | (a,b) :: xs => lo ≤ a ∧ a < b ∧ b ≤ limit ∧ Spaced (b+1) limit xs

theorem Spaced.weaken {xs : Ranges} {lo hi limit : ℕ}
    (h : Spaced hi limit xs) (le : lo ≤ hi) : Spaced lo limit xs := by
  cases xs with
  | nil => trivial
  | cons r xs =>
    obtain ⟨a,b⟩ := r
    exact ⟨le.trans h.1,h.2⟩

private def holes (limit : ℕ) : Ranges → ℕ → Ranges → Ranges
  | [], hi, rev => if hi < limit then ((hi,limit) :: rev).reverse else rev.reverse
  | (a,b) :: xs, hi, rev =>
    if a = b then holes limit xs hi rev
    else holes limit xs (max hi b) (if hi < a then (hi,a) :: rev else rev)

/-- Use the same sorted order as count. Its successful return validates
the endpoints and the sort order, even when the input contains ties. -/
def gaps (limit : ℕ) (xs : Ranges) :=
  holes limit (xs.mergeSort fun a b => decide (a.1 ≤ b.1)) 0 []

private theorem holes_aux {limit n : ℕ} (xs : Ranges) {lo last total : ℕ}
    (ok : sweep limit xs lo last total = some n) (hi : ℕ) :
    (∀ i, Contains xs i → lo ≤ i) ∧
    ∃ ys, (∀ rev, holes limit xs hi rev = rev.reverse ++ ys) ∧ Spaced hi limit ys ∧
      ∀ i, Contains ys i ↔ hi ≤ i ∧ i < limit ∧ ¬ Contains xs i := by
  induction xs generalizing lo last total hi with
  | nil =>
    refine ⟨by simp [Contains],?_⟩
    by_cases lt : hi < limit
    · refine ⟨[(hi,limit)],?_,⟨le_rfl,lt,le_rfl,True.intro⟩,?_⟩
      · intro rev
        rw [holes,ite_eq_left lt,List.reverse_cons]
      · simp [Contains]
    · refine ⟨[],?_,True.intro,?_⟩
      · intro rev
        rw [holes,ite_eq_right lt,List.append_nil]
      · intro i
        have empty : ¬ Contains [] i := by simp [Contains]
        exact iff_of_false empty (fun h => lt (h.1.trans_lt h.2.1))
  | cons r xs ih =>
    obtain ⟨a,b⟩ := r
    rw [sweep] at ok
    split at ok
    · rename_i h
      have lower := (ih (hi := hi) ok).1
      constructor
      · intro i mem
        rcases (contains_cons a b xs i).mp mem with front | tail
        · exact h.1.trans front.1
        · exact h.1.trans (lower i tail)
      by_cases empty : a = b
      · obtain ⟨ys,run,space,mem⟩ := (ih (hi := hi) ok).2
        refine ⟨ys,?_,space,?_⟩
        · intro rev
          rw [holes,ite_eq_left empty,run]
        · intro i
          rw [mem,contains_cons]
          have bad : ¬ (a ≤ i ∧ i < b) := by omega
          rw [or_iff_right bad]
      obtain ⟨ys,run,space,mem⟩ := (ih (hi := max hi b) ok).2
      by_cases lt : hi < a
      · refine ⟨(hi,a) :: ys,?_,⟨le_rfl,lt,h.2.1.trans h.2.2,space.weaken (by omega)⟩,?_⟩
        · intro rev
          rw [holes,ite_eq_right empty,ite_eq_left lt,run,List.reverse_cons,
            List.append_assoc,List.singleton_append]
        · intro i
          rw [contains_cons,mem,contains_cons]
          by_cases hit : Contains xs i
          · simp [hit,not_lt.mpr (lower i hit)]
          · simp only [hit,or_false,not_false_eq_true,and_true]
            omega
      · refine ⟨ys,?_,space.weaken (le_max_left _ _),?_⟩
        · intro rev
          rw [holes,ite_eq_right empty,ite_eq_right lt,run]
        · intro i
          rw [mem,contains_cons]
          by_cases hit : Contains xs i
          · simp [hit]
          · simp only [hit,or_false,not_false_eq_true,and_true]
            omega
    · contradiction

theorem gaps_exact {limit n : ℕ} {xs : Ranges} (ok : count limit xs = some n) :
    Spaced 0 limit (gaps limit xs) ∧
      ∀ i, Contains (gaps limit xs) i ↔ i < limit ∧ ¬ Contains xs i := by
  let cmp := fun a b : ℕ × ℕ => decide (a.1 ≤ b.1)
  have perm := List.mergeSort_perm xs cmp
  obtain ⟨ys,run,space,mem⟩ :=
    (holes_aux (limit := limit) (n := n) (xs.mergeSort cmp) (lo := 0) (last := 0) (total := 0) ok 0).2
  have same : gaps limit xs = ys := run []
  rw [same]
  refine ⟨space,?_⟩
  intro i
  rw [mem]
  simp only [Nat.zero_le,true_and,Contains,perm.mem_iff]

/-- A separated schedule needs no further sort to obtain the other
half of the run. In particular we can recover the union of the original
windows in chronological order by complementing the gaps. -/
def between (limit : ℕ) (xs : Ranges) := holes limit xs 0 []

private theorem sweep_spaced {lo limit : ℕ} {xs : Ranges} (h : Spaced lo limit xs)
    (hi total : ℕ) : ∃ n, sweep limit xs lo hi total = some n := by
  induction xs generalizing lo hi total with
  | nil => exact ⟨total,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Spaced] at h
    have next : Spaced a limit xs := h.2.2.2.weaken (by omega)
    have valid : lo ≤ a ∧ a ≤ b ∧ b ≤ limit := ⟨h.1,h.2.1.le,h.2.2.1⟩
    obtain ⟨n,ok⟩ := ih (lo := a) (hi := max hi b) (total := total + (b - max hi a)) next
    refine ⟨n,?_⟩
    rw [sweep,ite_eq_left valid,ok]

theorem Spaced.between_exact {limit : ℕ} {xs : Ranges} (h : Spaced 0 limit xs) :
    Spaced 0 limit (between limit xs) ∧
      ∀ i, Contains (between limit xs) i ↔ i < limit ∧ ¬ Contains xs i := by
  obtain ⟨_,ok⟩ := sweep_spaced h 0 0
  obtain ⟨ys,run,space,mem⟩ := (holes_aux xs ok 0).2
  have eq : between limit xs = ys := run []
  rw [eq]
  refine ⟨space,?_⟩
  intro i
  rw [mem,and_iff_right (Nat.zero_le i)]

end HasseCounting.Stack.Replay.Batch.Issued
