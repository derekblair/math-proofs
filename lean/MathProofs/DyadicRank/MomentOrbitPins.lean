import MathProofs.DyadicRank.MomentOrbitMinimum
import MathProofs.DyadicRank.MomentPinCount

/-! A table may use a different symmetry at each vertex. The
restoration rule only needs idempotence and equal profile values. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Finset Route Sieve Sieve.Pinned
variable {n p M : ℕ} {N : Input n} {w : Rows n p} {ρ : Fin n → Fin n}

def RepresentsPins (N : Input n) (w : Rows n p) (ρ : Fin n → Fin n) : Prop :=
  (∀ x, ρ (ρ x) = ρ x) ∧ ∀ j x, Pinned.entry N w j x = Pinned.entry N w j (ρ x)

theorem represents_least {e : Equiv.Perm (Fin n)} (he : Preserves N w e) :
    RepresentsPins N w (leastImage e) := by
  refine ⟨leastImage_fixed e,?_⟩
  intro j x
  obtain ⟨k,hk⟩ : ∃ k : ℕ, leastImage e x = (e : Fin n → Fin n)^[k] x :=
    jumps_hit e _ _
  rw [hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (he.entry_eq j _)

def orbitPins (d : PinDegrees n) (M : ℕ) (w : Rows n p) (ρ : Fin n → Fin n) :=
  (sparsePins d M w).filter fun i => ρ i.2 = i.2

def restoreOrbit (d : PinDegrees n) (M : ℕ) (w : Rows n p) (ρ : Fin n → Fin n)
    (z : ↥(orbitPins d M w ρ) → ℤ) (j : Coordinate n p) :=
  restorePins (orbitPins d M w ρ) z (rowKey M w j.1,ρ j.2)

theorem restoreOrbit_eq (hw : ∀ j, small M (w j)) (hρ : RepresentsPins N w ρ)
    (hg : pinGate (pinDegrees N) M w = true) :
    restoreOrbit (pinDegrees N) M w ρ (pinValues N w (orbitPins (pinDegrees N) M w ρ)) =
      fun j => Pinned.entry N w j.1 j.2 := by
  funext j
  rw [rowKey_entry N hw j.1 j.2,hρ.2 _ j.2]
  unfold restoreOrbit restorePins
  split
  · rfl
  · rename_i h
    have hf := rowKey_fixed hw ((pinGate_iff _ hw).mp hg).1 j.1
    by_cases hz : w (rowKey M w j.1) (ρ j.2) = 0
    · exact (Pinned.entry_zero N w _ _ hz).symm
    · refine (outside_site N w _ _ ?_).symm
      intro ha
      exact h (mem_filter.mpr ⟨mem_filter.mpr ⟨(keys_iff hw _).mpr ⟨hz,hf⟩,ha⟩,hρ.1 _⟩)

end DyadicRank.Cache.Slots.Deferred.Direct
