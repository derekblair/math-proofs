import MathProofs.DyadicRank.FlatOnlineLayout

/-! Keep a fitting layout unchanged. Otherwise the two capacities
can increase independently. Positive puts never shrink either one. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {m c s d : ℕ} {a : Pool m c} {t : Demand} {b : Bank}

def adapt (m c s d : ℕ) (b : Bank) : Bank × ℕ × ℕ :=
  if s = m ∧ d = c then (b,0,b.size) else
    let B := width s d
    let u := (obtainBank (empty B) 0 s d).1.2
    let v := relocate 0 m c 0 s d b u.data
    (v.1,v.2+(setup B 0 s d+bill u),b.size+u.meter.peak)

def adaptLimit (m c s d : ℕ) :=
  let B := width s d
  2*stop 0 m c+stop 0 s d+(setup B 0 s d+(20*B+22)*stop 0 s d)

theorem Present.adapt_spec (h : Present b a t) (hm : m ≤ s) (hc : c ≤ d) :
    let v := adapt m c s d b
    v.2.1 ≤ adaptLimit m c s d ∧ v.2.2 ≤ 2*stop 0 m c+3*stop 0 s d ∧
      ∃ q : Pool s d, Present v.1 q t ∧ ∀ i w, q.read i w = a.read i w := by
  by_cases he : s = m ∧ d = c
  · rw [adapt,ite_eq_left he]
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨Nat.zero_le _,h.bound.trans (Nat.le_add_right _ _),a,h,fun _ _ => rfl⟩
  rw [adapt,ite_eq_right he]
  obtain ⟨_,hu,hi,_,hf⟩ := supply (Packed.vertex_fit (stop 0 s d))
  obtain ⟨q,g,e,hr,hp⟩ := h.image.relocated hi hm (h.image.fits.bound.trans hc)
  have hl : Matches q t := by
    refine ⟨g.image.fits,h.lengths.size.trans e.total.symm,?_,
      fun j hj => h.lengths.outside j (hm.trans hj)⟩
    intro j hj
    rcases lt_or_ge j m with ha | ha
    · exact (h.lengths.inside j ha).trans (e.old j ha).symm
    · exact (h.lengths.outside j ha).trans (e.free j hj ha).symm
  have hw := move_probes h.image.fits hm 0 d
  have hv := (Nat.le_add_left _ _).trans hw
  exact ⟨Nat.add_le_add (hp.trans_le hv) hf,Nat.add_le_add h.bound hu.totals.2.2.2.2.2,
    q,⟨g.image,hl,(congrArg Nat.succ g.frame.size).trans hu.totals.1⟩,hr⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
