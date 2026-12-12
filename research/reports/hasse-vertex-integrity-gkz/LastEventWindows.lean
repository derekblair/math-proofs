import Mathlib

namespace LastEventWindows

/-- Exact semantic reduction: once a designated last event of each color is
known, each occurrence independently tests the release alarm of its
predecessors. The markers are positions of actual occurrences. -/
theorem all_before_iff_release {m k : ℕ} (w : Fin m → Fin k)
    (last : Fin k → Fin m) (R : Fin k → Fin k → Prop)
    (occ : ∀ c, w (last c) = c)
    (upper : ∀ t, t ≤ last (w t)) :
    (∀ i j : Fin m, R (w i) (w j) → i < j) ↔
    (∀ t : Fin m, ∀ c : Fin k, R c (w t) → last c < t) := by
  constructor
  · intro before t c rel
    exact before (last c) t (by simpa only [occ] using rel)
  · intro release i j rel
    exact lt_of_le_of_lt (upper i) (release j (w i) rel)

/-- The slot of a non-marker is precisely the first marker strictly after
it: the indices of earlier markers are strictly below that slot. This
isolates the integer-interval convention from the cardinality identity. -/
theorem passes_marker_iff {m k : ℕ} (p : Fin k → Fin m)
    (mono : StrictMono p) (t : Fin m) (g : Fin k)
    (past : ∀ h < g, p h < t) (next : t ≤ p g) (h : Fin k) :
    p h < t ↔ h < g := by
  constructor
  · intro a
    by_contra! b
    exact (not_lt_of_ge (le_trans next (mono.monotone b))) a
  · exact past h

/-- For a non-marker position in the slot just before the next marker,
the lower release thresholds and the upper own-color threshold can be
checked using only marker ranks, not the actual position. -/
theorem allowed_in_slot_iff {m k : ℕ} (p : Fin k → Fin m)
    (mono : StrictMono p) (t : Fin m) (g own : Fin k)
    (pred : Fin k → Prop) (past : ∀ h < g, p h < t) (next : t < p g) :
    ((∀ h, pred h → p h < t) ∧ t ≤ p own) ↔
    ((∀ h, pred h → h < g) ∧ g ≤ own) := by
  constructor
  · rintro ⟨released, alive⟩
    refine ⟨fun h hpred ↦ (passes_marker_iff p mono t g past next.le h).mp
      (released h hpred), ?_⟩
    by_contra! h
    exact (not_lt_of_ge alive) (past own h)
  · rintro ⟨released, alive⟩
    exact ⟨fun h hpred ↦ past h (released h hpred),
      le_trans next.le (mono.monotone alive)⟩

#print axioms all_before_iff_release
#print axioms passes_marker_iff
#print axioms allowed_in_slot_iff
end LastEventWindows
