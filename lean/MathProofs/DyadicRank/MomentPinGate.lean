import MathProofs.DyadicRank.MomentPinMask

/-! A first pass over the support flags can reject the entire
instance. Signs play no role in this test. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Finset Route Sieve Sieve.Pinned
variable {n p M : ℕ}

def pinGate (d : PinDegrees n) (M : ℕ) (w : Rows n p) :=
  (profileGuard M w).1 &&
    decide (p ≤ d.mid.card ∧ ∀ j ∈ (univ : Finset (Role p)),
      ∃ a ∈ d.sites j, (probeWeight M (w j a)).1 = true)

def sparsePins (d : PinDegrees n) (M : ℕ) (w : Rows n p) :=
  (profileKeys M w).filter fun j => j.2 ∈ d.sites j.1

theorem pinGate_iff (d : PinDegrees n) {w : Rows n p} (hw : ∀ j, small M (w j)) :
    pinGate d M w = true ↔ (profileGuard M w).1 = true ∧ p ≤ d.mid.card ∧
      ∀ j : Role p, ∃ a ∈ d.sites j, w j a ≠ 0 := by
  have h (j : Role p) (a : Fin n) := probeWeight_eq (hw j a)
  simp only [pinGate,Bool.and_eq_true,decide_eq_true_eq,mem_univ,true_implies,h]

theorem sparsePins_pos {d : PinDegrees n} {w : Rows n p} (hw : ∀ j, small M (w j))
    (hg : pinGate d M w = true) : 0 < (sparsePins d M w).card := by
  obtain ⟨a,ha,hw'⟩ := ((pinGate_iff d hw).mp hg).2.2 (.inl false)
  exact card_pos.mpr ⟨(.inl false,a),mem_filter.mpr ⟨(keys_iff hw _).mpr ⟨hw',rfl⟩,ha⟩⟩

theorem pinGate_zero (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j))
    (hg : pinGate (pinDegrees N) M w ≠ true) (j : Coordinate n p) :
    Pinned.entry N w j.1 j.2 = 0 := by
  by_cases h : (profileGuard M w).1 = true
  · unfold Pinned.entry
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun f _ => ?_
    split
    · by_contra hs
      obtain ⟨hm,hv⟩ := degree_sites N w hs
      exact hg ((pinGate_iff _ hw).mpr ⟨h,hm,fun i => ⟨imageOf x y f i,hv i⟩⟩)
    · rfl
  · exact guard_zero N hw h j

end DyadicRank.Cache.Slots.Deferred.Direct
