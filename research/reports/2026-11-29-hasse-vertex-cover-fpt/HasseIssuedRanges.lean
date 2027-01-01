import HasseActionEvents

/-! Count distinct positions in a list of half-open intervals.
The running total adds only the part beyond the previous right
endpoint. This permits overlaps, including repeated single steps. -/
namespace HasseCounting.Stack.Replay.Batch.Issued

abbrev Ranges := List (ℕ × ℕ)

def Contains (xs : Ranges) (i : ℕ) := ∃ r ∈ xs, r.1 ≤ i ∧ i < r.2

theorem contains_cons (a b : ℕ) (xs : Ranges) (i : ℕ) :
    Contains ((a,b) :: xs) i ↔ a ≤ i ∧ i < b ∨ Contains xs i := by
  constructor
  · rintro ⟨r,mem,le,lt⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Or.inl ⟨le,lt⟩
    · exact Or.inr ⟨r,tail,le,lt⟩
  · rintro (⟨le,lt⟩ | ⟨r,h,le,lt⟩)
    · exact ⟨(a,b),List.mem_cons_self,le,lt⟩
    · exact ⟨r,List.mem_cons_of_mem _ h,le,lt⟩

def sweep (limit : ℕ) : Ranges → ℕ → ℕ → ℕ → Option ℕ
  | [], _, _, total => some total
  | (a,b) :: xs, lo, hi, total =>
    if lo ≤ a ∧ a ≤ b ∧ b ≤ limit then
      sweep limit xs a (max hi b) (total + (b - max hi a))
    else none

def count (limit : ℕ) (xs : Ranges) :=
  sweep limit (xs.mergeSort fun a b => decide (a.1 ≤ b.1)) 0 0 0

private theorem count_aux (limit : ℕ) (xs : Ranges) (lo hi : ℕ) (u : Finset ℕ)
    (bounded : u ⊆ Finset.range limit) (front : ∀ i, lo ≤ i → (i ∈ u ↔ i < hi))
    {n : ℕ} (ok : sweep limit xs lo hi u.card = some n) :
    ∃ s : Finset ℕ, s ⊆ Finset.range limit ∧ s.card = n ∧
      ∀ i, i ∈ s ↔ i ∈ u ∨ Contains xs i := by
  induction xs generalizing lo hi u with
  | nil =>
    refine ⟨u,bounded,Option.some.inj ok,?_⟩
    simp [Contains]
  | cons r xs ih =>
    obtain ⟨a,b⟩ := r
    rw [sweep] at ok
    split at ok
    · rename_i h
      let more := Finset.Ico (max hi a) b
      let v := u ∪ more
      have mem (i : ℕ) : i ∈ v ↔ i ∈ u ∨ a ≤ i ∧ i < b := by
        change i ∈ u ∪ Finset.Ico (max hi a) b ↔ _
        rw [Finset.mem_union,Finset.mem_Ico]
        by_cases le : a ≤ i
        · rw [front i (h.1.trans le)]
          omega
        · have bad : ¬ max hi a ≤ i := by omega
          simp [bad,le]
      have bound : v ⊆ Finset.range limit := by
        intro i hv
        rcases (mem i).mp hv with old | add
        · exact bounded old
        · exact Finset.mem_range.mpr (add.2.trans_le h.2.2)
      have last (i : ℕ) (le : a ≤ i) : i ∈ v ↔ i < max hi b := by
        rw [mem,front i (h.1.trans le)]
        omega
      have disjoint : Disjoint u more := by
        rw [Finset.disjoint_left]
        intro i hn hm
        have hit := Finset.mem_Ico.mp hm
        have lt := (front i (by omega)).mp hn
        omega
      have size : v.card = u.card + (b - max hi a) := by
        change (u ∪ Finset.Ico (max hi a) b).card = _
        rw [Finset.card_union_of_disjoint disjoint,Nat.card_Ico]
      rw [← size] at ok
      obtain ⟨s,sub,card,exactly⟩ := ih a (max hi b) v bound last ok
      refine ⟨s,sub,card,?_⟩
      intro i
      rw [exactly,mem,or_assoc,contains_cons]
    · contradiction

/-- No expanded set is constructed by the counter. The proof gives
the exact set and rules out positions at or after the stopping time. -/
theorem count_exact {limit n : ℕ} {xs : Ranges} (ok : count limit xs = some n) :
    ∃ s : Finset ℕ, s ⊆ Finset.range limit ∧ s.card = n ∧
      ∀ i, i ∈ s ↔ Contains xs i := by
  let cmp := fun a b : ℕ × ℕ => decide (a.1 ≤ b.1)
  have perm := List.mergeSort_perm xs cmp
  obtain ⟨s,sub,size,mem⟩ := count_aux limit (xs.mergeSort cmp) 0 0 ∅
    (by simp) (by simp) (n := n) ok
  refine ⟨s,sub,size,?_⟩
  intro i
  rw [mem]
  simp only [Finset.notMem_empty,false_or,Contains,perm.mem_iff]

theorem count_full {limit n : ℕ} {xs : Ranges} (ok : count limit xs = some n) :
    n = limit ↔ ∀ i < limit, Contains xs i := by
  obtain ⟨s,sub,size,mem⟩ := count_exact ok
  constructor
  · intro eq i lt
    have all : s = Finset.range limit :=
      Finset.eq_of_subset_of_card_le sub ((Finset.card_range limit).trans (size.trans eq).symm).le
    exact (mem i).mp (by rw [all]; exact Finset.mem_range.mpr lt)
  · intro all
    have full : Finset.range limit ⊆ s :=
      fun i hi => (mem i).mpr (all i (Finset.mem_range.mp hi))
    have same : s = Finset.range limit :=
      Finset.ext fun _ => ⟨fun h => sub h,fun h => full h⟩
    rw [← size,same,Finset.card_range]

def includeEvents (xs : Ranges) (es : Events) : Ranges :=
  xs ++ es.map fun e => (e.1,e.1+1)

theorem include_iff (xs : Ranges) (es : Events) (i : ℕ) :
    Contains (includeEvents xs es) i ↔ Contains xs i ∨ ∃ z, (i,z) ∈ es := by
  constructor
  · rintro ⟨r,h,le,lt⟩
    rcases List.mem_append.mp h with x | y
    · exact Or.inl ⟨r,x,le,lt⟩
    · obtain ⟨⟨j,z⟩,mem,rfl⟩ := List.mem_map.mp y
      change j ≤ i at le
      change i < j+1 at lt
      exact Or.inr ⟨z,by rwa [show i = j by omega]⟩
  · rintro (⟨r,h,le,lt⟩ | ⟨z,h⟩)
    · exact ⟨r,List.mem_append.mpr (.inl h),le,lt⟩
    · exact ⟨(i,i+1),List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(i,z),h,rfl⟩)),
        le_rfl,Nat.lt_succ_self _⟩

end HasseCounting.Stack.Replay.Batch.Issued
