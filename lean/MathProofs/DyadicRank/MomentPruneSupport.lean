import MathProofs.DyadicRank.MomentPinMask

/-! An arc that participates in a nonzero injection must serve one
of two purposes. Compute the possible roles of each vertex before
searching for two-step walks. -/
noncomputable section
namespace DyadicRank.MomentPrune
open Cache.Slots.Deferred.Direct
open Finset Route Sieve Sieve.Pinned
variable {n p M : ℕ}

structure Masks (n : ℕ) where
  src : Finset (Fin n)
  mid : Finset (Fin n)
  dst : Finset (Fin n)

/-- The degree thresholds use the distinct neighbors of the input.
Each middle role has the same degree test. -/
def masks (d : PinDegrees n) (M : ℕ) (w : Rows n p) : Masks n :=
  ⟨(d.sites (.inl false : Role p)).filter fun x => (probeWeight M (w (.inl false) x)).1 = true,
   d.mid.filter fun a => ∃ i : Fin p, (probeWeight M (w (.inr i) a)).1 = true,
   (d.sites (.inl true : Role p)).filter fun y => (probeWeight M (w (.inl true) y)).1 = true⟩

def keep (s : Masks n) (x y : Fin n) : Bool :=
  (decide (x ∈ s.src) && decide (y ∈ s.mid)) ||
    (decide (x ∈ s.mid) && decide (y ∈ s.dst))

theorem keep_iff (s : Masks n) (x y : Fin n) :
    keep s x y = true ↔ x ∈ s.src ∧ y ∈ s.mid ∨ x ∈ s.mid ∧ y ∈ s.dst := by
  simp only [keep,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem keep_nonzero (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j))
    {x y : Fin n} {f : Fin p → Fin n} (h : summand N w x y f ≠ 0) (i : Fin p) :
    let s := masks (pinDegrees N) M w
    keep s x (f i) = true ∧ keep s (f i) y = true := by
  intro s
  have hv := (degree_sites N w h).2
  have ht (j : Role p) :
      (probeWeight M (w j (imageOf x y f j))).1 = true := by
    rw [probeWeight_eq (hw j _)]
    exact decide_eq_true (hv j).2
  have hx : x ∈ s.src := mem_filter.mpr ⟨(hv (.inl false)).1,ht (.inl false)⟩
  have hy : y ∈ s.dst := mem_filter.mpr ⟨(hv (.inl true)).1,ht (.inl true)⟩
  have hi : f i ∈ s.mid := mem_filter.mpr ⟨(hv (.inr i)).1,i,ht (.inr i)⟩
  exact ⟨(keep_iff _ _ _).mpr (Or.inl ⟨hx,hi⟩),(keep_iff _ _ _).mpr (Or.inr ⟨hi,hy⟩)⟩

end DyadicRank.MomentPrune
