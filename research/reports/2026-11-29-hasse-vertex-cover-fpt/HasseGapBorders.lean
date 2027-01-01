import HasseGapSelection

/-! A whole gap can be identified directly in the observation windows.
The two neighbouring positions must be observed unless they lie outside
the domain. An empty window at an interior cut has no effect. -/
namespace HasseCounting.Stack.Replay.Batch.Issued
variable {lo stop prior a b : ℕ} {xs : Ranges}

theorem Spaced.separate (h : Spaced lo stop xs) {r s : ℕ × ℕ}
    (hr : r ∈ xs) (hs : s ∈ xs) :
    r = s ∨ r.2 < s.1 ∨ s.2 < r.1 := by
  induction xs generalizing lo with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨c,d⟩ := x
    rw [Spaced] at h
    rcases List.mem_cons.mp hr with rfl | tr
    · rcases List.mem_cons.mp hs with rfl | ts
      · exact .inl rfl
      · exact .inr (.inl (h.2.2.2.bounds ts).1)
    · rcases List.mem_cons.mp hs with rfl | ts
      · exact .inr (.inr (h.2.2.2.bounds tr).1)
      · exact ih h.2.2.2 tr ts

theorem gap_iff (ok : count stop xs = some prior) :
    (a,b) ∈ gaps stop xs ↔
      a < b ∧ b ≤ stop ∧
      (a = 0 ∨ Contains xs (a-1)) ∧ (b = stop ∨ Contains xs b) ∧
      ∀ i, a ≤ i → i < b → ¬ Contains xs i := by
  obtain ⟨order,missing⟩ := gaps_exact ok
  constructor
  · intro mem
    have bounds := (order.bounds mem).2
    change a < b ∧ b ≤ stop at bounds
    refine ⟨bounds.1,bounds.2,?_,?_,?_⟩
    · by_cases zero : a = 0
      · exact .inl zero
      right
      by_contra miss
      obtain ⟨r,hr,low,high⟩ := (missing (a-1)).mpr ⟨by omega,miss⟩
      rcases order.separate mem hr with rfl | later | earlier <;> dsimp only at * <;> omega
    · by_cases last : b = stop
      · exact .inl last
      right
      by_contra miss
      obtain ⟨r,hr,low,high⟩ := (missing b).mpr ⟨by omega,miss⟩
      rcases order.separate mem hr with rfl | later | earlier <;> dsimp only at * <;> omega
    · exact fun i l u => ((missing i).mp ⟨_,mem,l,u⟩).2
  · rintro ⟨pos,limit,left,right,clear⟩
    obtain ⟨⟨c,d⟩,mem,low,high⟩ := (missing a).mpr ⟨pos.trans_le limit,clear a le_rfl pos⟩
    change c ≤ a at low
    change a < d at high
    have first : c = a := by
      rcases left with zero | hit
      · omega
      by_contra ne
      exact ((missing (a-1)).mp ⟨(c,d),mem,by dsimp; omega,by dsimp; omega⟩).2 hit
    have last : d = b := by
      have upper : d ≤ stop := (order.bounds mem).2.2
      rcases lt_trichotomy d b with before | eq | after
      · obtain ⟨r,hr,l,u⟩ := (missing d).mpr ⟨by omega,clear d high.le before⟩
        rcases order.separate mem hr with rfl | later | earlier <;> dsimp only at * <;> omega
      · exact eq
      · rcases right with endAt | hit
        · omega
        exact (((missing b).mp ⟨(c,d),mem,low.trans pos.le,after⟩).2 hit).elim
    rwa [← first,← last]

end HasseCounting.Stack.Replay.Batch.Issued
