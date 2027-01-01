import MathProofs.DyadicRank.FlatInPlaceAdapt

/-! The first vacant handle and the live bit count are known from
the two scans. The editor checks them again on the enlarged image. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
open Online (State)
variable {m c s d w : ℕ} {b : Bank} {a : Pool m c} {t : Demand}

def write (m c s d live : ℕ) (b : Bank) (x : Word w) : (Option ℕ × State) × ℕ :=
  let v := adapt m c s d live b
  let u := insert 0 s d v.1 x
  ((u.1.1,⟨s,d,u.1.2⟩),v.2+u.2)

theorem write_spec (h : Image 0 a b) (g : Matches a t) (hm : m ≤ s) (hc : c ≤ d)
    (hg : t.gap < s) (hd : t.used+w ≤ d) (hw : 0 < w) (x : Word w) :
    let r := write m c s d t.used b x
    r.1.1 = some t.gap ∧ r.2 ≤ stop 0 m c+stop 0 s d+editLimit s d ∧
      Extent (stop 0 s d) b r.1.2.data ∧
      ∃ q : Pool s d, Image 0 q r.1.2.data ∧ Matches q (t.next (.put w x)) ∧
        q.read t.gap w = some x ∧
        ∀ i v (y : Word v), a.read i v = some y → q.read i v = some y := by
  obtain ⟨hp,u,f,e,hr⟩ := adapt_spec h g hm hc
  have hf : u.Room w := ⟨hw,e.gap.symm.trans_lt hg,by rw [← e.size]; exact hd⟩
  obtain ⟨hi,hz,k⟩ := f.image.insert_eq x
  obtain ⟨ha,_,_,_,hx,_⟩ := insert_spec e.fits hf x
  rw [← e.gap] at ha hx
  refine ⟨hi.trans ha,Nat.add_le_add hp (hz.trans_le (insert_le e.fits x)),
    extent_of (f.frame.trans k.frame),step u (.put w x),k.image,e.put hf x,hx,?_⟩
  intro i v y hy
  exact (step_spec e.fits (.put w x)).2 i v y ((hr i v).trans hy) (by intro he; cases he)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
