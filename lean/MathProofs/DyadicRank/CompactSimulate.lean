import MathProofs.DyadicRank.CompactDemand

/-! Match the next length table and total against the unbounded
schedule. An idle or out-of-range release is a successful no-op. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Arena (Word)
variable {m c i w : ℕ} {a : Pool m c} {b : Demand}

theorem Matches.edit (h : Matches a b) {u : Pool m c} (hf : u.Fits)
    (hi : i < m) (e : Edit a u i w) :
    Matches u (b.edit i w (u.pos m)) := by
  refine ⟨hf,rfl,?_,?_⟩
  · intro j hj
    by_cases he : j = i
    · subst j
      simp only [Demand.edit,ite_eq_left rfl,e.here]
    · simp only [Demand.edit,ite_eq_right he,h.inside j hj,e.away j he]
  · intro j hj
    have he : j ≠ i := by omega
    simp only [Demand.edit,ite_eq_right he,h.outside j hj]

theorem Matches.put (h : Matches a b) (hr : a.Room w) (x : Word w) :
    Matches (step a (.put w x)) (b.next (.put w x)) := by
  have hg := (gap_spec a).2.1 hr.2.1
  have e := (place_spec h.fits hr.2.1 hg x hr.1 hr.2.2).1
  have hf := e.fits h.fits hr.2.1 (hr.2.2.trans (Nat.le_add_right _ _))
  have hp := e.edit.after hr.2.1
  rw [hg,add_zero] at hp
  rw [step,insert_eq h.fits,ite_eq_left hr,Demand.next,h.gap,h.size,← hp]
  exact h.edit hf hr.2.1 e.edit

theorem Matches.drop (h : Matches a b) (i : ℕ) :
    Matches (step a (.drop i)) (b.next (.drop i)) := by
  rw [step,retire_eq h.fits]
  by_cases hi : i < m
  · rw [ite_eq_left hi]
    by_cases hz : a.len i = 0
    · rw [ite_eq_left hz]
      exact h.idle ((h.inside i hi).trans hz)
    · rw [ite_eq_right hz]
      obtain ⟨e,hp,_⟩ := close_spec h.fits hi
      have hs : b.used-b.len i = (a.close i).pos m := by
        rw [h.size,h.inside i hi]
        omega
      rw [Demand.next,hs]
      exact h.edit (close_fits h.fits hi) hi e.edit
  · rw [ite_eq_right hi]
    exact h.idle (h.outside i (le_of_not_gt hi))

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
