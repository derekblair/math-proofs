import MathProofs.DyadicRank.MomentPinGate

/-! The row representative is used for both the key lookup and
the proof that a missing coordinate is zero. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Finset Route Sieve Sieve.Pinned
variable {n p M : ℕ}

theorem outside_site (N : Input n) (w : Rows n p) (j : Role p) (a : Fin n)
    (ha : a ∉ (pinDegrees N).sites j) : Pinned.entry N w j a = 0 := by
  unfold Pinned.entry
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun f _ => ?_
  split
  · rename_i he
    by_contra hs
    exact ha (he ▸ ((degree_sites N w hs).2 j).1)
  · rfl

def restoreSparse (d : PinDegrees n) (M : ℕ) (w : Rows n p)
    (z : ↥(sparsePins d M w) → ℤ) (j : Coordinate n p) :=
  restorePins (sparsePins d M w) z (rowKey M w j.1,j.2)

theorem restoreSparse_eq (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j))
    (hg : pinGate (pinDegrees N) M w = true) :
    restoreSparse (pinDegrees N) M w (pinValues N w (sparsePins (pinDegrees N) M w)) =
      fun j => Pinned.entry N w j.1 j.2 := by
  funext j
  rw [rowKey_entry N hw j.1 j.2]
  unfold restoreSparse restorePins
  split
  · rfl
  · rename_i h
    have hf := rowKey_fixed hw ((pinGate_iff _ hw).mp hg).1 j.1
    by_cases hz : w (rowKey M w j.1) j.2 = 0
    · exact (Pinned.entry_zero N w _ _ hz).symm
    · refine (outside_site N w _ _ ?_).symm
      intro ha
      exact h (mem_filter.mpr ⟨(keys_iff hw _).mpr ⟨hz,hf⟩,ha⟩)

end DyadicRank.Cache.Slots.Deferred.Direct
