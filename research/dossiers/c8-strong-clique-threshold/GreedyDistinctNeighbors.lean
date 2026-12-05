import Lean

namespace C8StrongClique
universe u
variable {α : Type u}

/-- A list of choices selects one member of each row, in order. -/
inductive Selects : List α → List (List α) → Prop
  | nil : Selects [] []
  | cons {a : α} {s : List α} {as : List α} {ss : List (List α)} :
      a ∈ s → Selects as ss → Selects (a :: as) (s :: ss)

private theorem greedyAux (rows : List (List α)) (used : List α)
    (hnd : ∀ s ∈ rows, s.Nodup)
    (hsize : ∀ (i : Nat) (hi : i < rows.length),
      used.length + i < (rows[i]).length) :
    ∃ picked, Selects picked rows ∧ picked.Nodup ∧
      ∀ a ∈ picked, a ∉ used := by
  classical
  induction rows generalizing used with
  | nil =>
    exact ⟨[], Selects.nil, by simp, by simp⟩
  | cons s ss ih =>
    have hs : s.Nodup := hnd s (by simp)
    have hbig : used.length < s.length := by
      have hb := hsize 0 (by simp)
      change used.length + 0 < s.length at hb
      simpa using hb
    have hfresh : ∃ a ∈ s, a ∉ used := by
      by_cases h : ∃ a ∈ s, a ∉ used
      · exact h
      · exfalso
        apply (Nat.not_le_of_lt hbig)
        apply hs.length_le_of_subset
        intro a ha
        by_cases hm : a ∈ used
        · exact hm
        · exact False.elim (h ⟨a, ha, hm⟩)
    obtain ⟨a, ha, hfree⟩ := hfresh
    have htail : ∀ t ∈ ss, t.Nodup :=
      fun t ht => hnd t (by simp [ht])
    have hbudget : ∀ (i : Nat) (hi : i < ss.length),
        (a :: used).length + i < (ss[i]).length := by
      intro i hi
      have hb := hsize (i + 1) (by simpa using hi)
      change used.length + (i + 1) < (ss[i]).length at hb
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb
    obtain ⟨picked, hp, hpnd, havoid⟩ := ih (a :: used) htail hbudget
    refine ⟨a :: picked, Selects.cons ha hp, List.nodup_cons.mpr ⟨?_, hpnd⟩, ?_⟩
    · intro h
      exact havoid a h (by simp)
    · intro b hb
      rcases List.mem_cons.mp hb with h | h
      · simpa [h] using hfree
      · exact fun hu => havoid b h (by simp [hu])

/-- If the zero-indexed row i lists at least i+1 distinct available
neighbors, one can select a different neighbor from every row. -/
theorem greedyDistinctNeighbors (rows : List (List α))
    (hnd : ∀ s ∈ rows, s.Nodup)
    (hsize : ∀ (i : Nat) (hi : i < rows.length), i < (rows[i]).length) :
    ∃ picked, Selects picked rows ∧ picked.Nodup := by
  obtain ⟨picked, hp, hpnd, _⟩ := greedyAux rows [] hnd (by simpa using hsize)
  exact ⟨picked, hp, hpnd⟩

#print axioms greedyDistinctNeighbors
end C8StrongClique
