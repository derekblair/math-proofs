import Mathlib

namespace JumpCliqueExtrema
variable {V W : Type*} [LinearOrder W]

def high (r : V → W) (A : Finset V) (h : A.Nonempty) : W :=
  (A.image r).max' (h.image r)

def low (r : V → W) (A : Finset V) (h : A.Nonempty) : W :=
  (A.image r).min' (h.image r)

theorem le_high (r : V → W) (A : Finset V) (h : A.Nonempty)
    {x : V} (hx : x ∈ A) : r x ≤ high r A h :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)

theorem low_le (r : V → W) (A : Finset V) (h : A.Nonempty)
    {x : V} (hx : x ∈ A) : low r A h ≤ r x :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)

theorem high_attained (r : V → W) (A : Finset V) (h : A.Nonempty) :
    ∃ x ∈ A, r x = high r A h :=
  Finset.mem_image.mp (Finset.max'_mem _ (h.image r))

theorem low_attained (r : V → W) (A : Finset V) (h : A.Nonempty) :
    ∃ x ∈ A, r x = low r A h :=
  Finset.mem_image.mp (Finset.min'_mem _ (h.image r))

/-- All rank tests on a complete source–target rectangle reduce to a
single strict comparison between attained extrema. -/
theorem rectangle_iff (r : V → W) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (∀ x ∈ A, ∀ y ∈ B, r x < r y) ↔ high r A hA < low r B hB := by
  constructor
  · intro h
    obtain ⟨x,hx,ex⟩ := high_attained r A hA
    obtain ⟨y,hy,ey⟩ := low_attained r B hB
    rw [← ex, ← ey]
    exact h x hx y hy
  · intro h x hx y hy
    exact (le_high r A hA hx).trans_lt (h.trans_le (low_le r B hB hy))

theorem union_high [DecidableEq V] (r : V → W) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hU : (A ∪ B).Nonempty) :
    high r (A ∪ B) hU = max (high r A hA) (high r B hB) := by
  obtain ⟨a,ha,ea⟩ := high_attained r A hA
  obtain ⟨b,hb,eb⟩ := high_attained r B hB
  obtain ⟨u,hu,eu⟩ := high_attained r (A ∪ B) hU
  apply le_antisymm
  · rw [← eu]
    rcases Finset.mem_union.mp hu with h | h
    · exact (le_high r A hA h).trans (le_max_left _ _)
    · exact (le_high r B hB h).trans (le_max_right _ _)
  · rw [← ea, ← eb]
    exact max_le (le_high r _ hU (Finset.mem_union_left _ ha))
      (le_high r _ hU (Finset.mem_union_right _ hb))

theorem union_low [DecidableEq V] (r : V → W) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hU : (A ∪ B).Nonempty) :
    low r (A ∪ B) hU = min (low r A hA) (low r B hB) := by
  obtain ⟨a,ha,ea⟩ := low_attained r A hA
  obtain ⟨b,hb,eb⟩ := low_attained r B hB
  obtain ⟨u,hu,eu⟩ := low_attained r (A ∪ B) hU
  apply le_antisymm
  · rw [← ea, ← eb]
    exact le_min (low_le r _ hU (Finset.mem_union_left _ ha))
      (low_le r _ hU (Finset.mem_union_right _ hb))
  · rw [← eu]
    rcases Finset.mem_union.mp hu with h | h
    · exact (min_le_left _ _).trans (low_le r A hA h)
    · exact (min_le_right _ _).trans (low_le r B hB h)

#print axioms rectangle_iff
#print axioms union_high
#print axioms union_low

/-- Handle empty source or target profiles without choosing dummy extrema. -/
theorem rectangle_iff_allow_empty (r : V → W) (A B : Finset V) :
    (∀ x ∈ A, ∀ y ∈ B, r x < r y) ↔
      ∀ (hA : A.Nonempty) (hB : B.Nonempty), high r A hA < low r B hB := by
  constructor
  · intro h ha hb
    exact (rectangle_iff r ha hb).mp h
  · intro h x hx y hy
    exact (rectangle_iff r ⟨x,hx⟩ ⟨y,hy⟩).mpr (h ⟨x,hx⟩ ⟨y,hy⟩) x hx y hy

/-- One marked selected arc must have equal ranks; all other edges in
the join are strict. The three remaining rectangles admit independent
empty-safe extremum tests. -/
theorem marked_rectangle_iff [DecidableEq V] (r : V → W)
    {A B : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    (∀ x ∈ A, ∀ y ∈ B, if x = a ∧ y = b then r x = r y else r x < r y) ↔
      r a = r b ∧
      (∀ x ∈ A.erase a, r x < r b) ∧
      (∀ y ∈ B.erase b, r a < r y) ∧
      (∀ x ∈ A.erase a, ∀ y ∈ B.erase b, r x < r y) := by
  constructor
  · intro h
    refine ⟨by simpa using h a ha b hb, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hx
      simpa [hn] using h x hm b hb
    · intro y hy
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hy
      simpa [hn] using h a ha y hm
    · intro x hx y hy
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hx
      simpa [hn] using h x hm y (Finset.mem_of_mem_erase hy)
  · rintro ⟨hab,hx,hy,hxy⟩ x hxm y hym
    by_cases hxa : x = a <;> by_cases hyb : y = b <;> simp [hxa,hyb]
    · exact hab
    · exact hy y (Finset.mem_erase.mpr ⟨hyb,hym⟩)
    · exact hx x (Finset.mem_erase.mpr ⟨hxa,hxm⟩)
    · exact hxy x (Finset.mem_erase.mpr ⟨hxa,hxm⟩)
        y (Finset.mem_erase.mpr ⟨hyb,hym⟩)

#print axioms rectangle_iff_allow_empty
#print axioms marked_rectangle_iff
end JumpCliqueExtrema
