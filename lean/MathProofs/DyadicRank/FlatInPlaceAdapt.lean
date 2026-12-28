import MathProofs.DyadicRank.FlatInPlaceExtend

/-! Reuse a fitting layout. Otherwise extend the single port by
the shortfall and keep every guarded read through the two moves. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
variable {m c s d : ℕ} {b : Bank} {a : Pool m c} {t : Demand}

def adapt (m c s d live : ℕ) (b : Bank) :=
  if s = m ∧ d = c then (b,0) else
    reshape m c s d live (extend (stop 0 s d) b)

theorem adapt_spec (h : Image 0 a b) (g : Matches a t) (hm : m ≤ s) (hc : c ≤ d) :
    let r := adapt m c s d t.used b
    r.2 ≤ stop 0 m c+stop 0 s d ∧
      ∃ q : Pool s d, Changed 0 (extend (stop 0 s d) b) r.1 q ∧
        Matches q t ∧ ∀ i w, q.read i w = a.read i w := by
  by_cases he : s = m ∧ d = c
  · rw [adapt,ite_eq_left he]
    rw [he.1,he.2]
    have hz : extend (stop 0 m c) b = b := by
      rw [extend,Nat.sub_eq_zero_of_le h.space,Elastic.pad]
    exact ⟨Nat.zero_le _,a,by rw [hz]; exact h.idle,g,fun _ _ => rfl⟩
  rw [adapt,ite_eq_right he,g.size]
  have hs : stop 0 s d ≤ (extend (stop 0 s d) b).size := by
    rw [extend_size]
    exact le_max_right _ _
  obtain ⟨hp,q,f,r,hr⟩ := reshape_spec (extend_image h _) hm hc hs
  have hl : Matches q t := by
    refine ⟨f.image.fits,g.size.trans r.total.symm,?_,fun j hj => g.outside j (hm.trans hj)⟩
    intro j hj
    rcases lt_or_ge j m with hi | hi
    · exact (g.inside j hi).trans (r.old j hi).symm
    · exact (g.outside j hi).trans (r.free j hj hi).symm
  have ht := h.fits.bound
  exact ⟨hp.trans_le (by unfold stop base; omega),q,f,hl,hr⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
