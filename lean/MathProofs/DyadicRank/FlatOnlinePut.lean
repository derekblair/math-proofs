import MathProofs.DyadicRank.FlatOnlineAdapt

/-! At a target chosen from live lengths, a positive insertion
always returns the least vacant handle in the unbounded model. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {m c s d w : ℕ} {a : Pool m c} {b : Bank} {t : Demand}

def write (m c s d : ℕ) (b : Bank) (x : Word w) :=
  let v := adapt m c s d b
  let u := insert 0 s d v.1 x
  ((u.1.1,State.mk s d u.1.2),v.2.1+u.2,v.2.2)

theorem Present.write_spec (h : Present b a t) (hm : m ≤ s) (hc : c ≤ d)
    (hg : t.gap < s) (hd : t.used+w ≤ d) (hw : 0 < w) (x : Word w) :
    let v := write m c s d b x
    v.1.1 = some t.gap ∧ v.2.1 ≤ adaptLimit m c s d + editLimit s d ∧
      v.2.2 ≤ 2*stop 0 m c+3*stop 0 s d ∧
      ∃ q : Pool s d, Present v.1.2.data q (t.next (.put w x)) ∧
        q.read t.gap w = some x ∧ ∀ j, j ≠ t.gap → ∀ r, q.read j r = a.read j r := by
  obtain ⟨hp,hv,u,g,hr⟩ := h.adapt_spec hm hc
  have hf : u.Room w := ⟨hw,g.lengths.gap.symm.trans_lt hg,by rw [← g.lengths.size]; exact hd⟩
  obtain ⟨hi,hz,e⟩ := g.image.insert_eq x
  obtain ⟨ha,_,_,_,hx,hy⟩ := insert_spec g.image.fits hf x
  rw [← g.lengths.gap] at ha hx hy
  refine ⟨hi.trans ha,Nat.add_le_add hp (hz.trans_le (insert_le g.image.fits x)),hv,
    step u (.put w x),⟨e.image,g.lengths.put hf x,?_⟩,hx,?_⟩
  · exact (congrArg Nat.succ e.frame.size).trans g.size
  · intro j hj r
    exact (hy j hj r).trans (hr _ _)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
