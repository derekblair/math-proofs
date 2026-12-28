import MathProofs.DyadicRank.FlatSupplyPrice
import MathProofs.DyadicRank.FlatFresh

/-! A suspended ticket does not contain a physical pointer. Its
validity depends only on the guarded read at the original handle. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
open Route (Input)
variable {A B k m c s d n p i : ℕ} {a : Pool m c} {b : Memory A} {N : Input n}

def Suspended (a : Pool m c) (i : ℕ) (N : Input n) (p : ℕ) : Prop :=
  ∃ u t, a.read i (pageWidth n) = some (encodePage u) ∧
    PageReady u ∧ Resident u 0 t N p ∧ t.h0.val = 0 ∧ t.d0.val = 0

theorem Suspended.survives (f : Suspended a i N p) (h : a.Fits) (ops : List Op)
    (hi : Op.drop i ∉ ops) : Suspended (run a ops) i N p := by
  obtain ⟨u,t,hx,hu⟩ := f
  exact ⟨u,t,(held h hx ops hi).2,hu⟩

theorem Suspended.migrate (f : Suspended a i N p) (hb : Ready b)
    (h : Image k a b.data) (hm : m ≤ s) (hd : a.pos m ≤ d) (hz : stop 0 s d < 2^B) :
    let r := Physical.migrate B k m c s d b
    r.1.1 = true ∧ Sized r.1.2 (stop 0 s d) ∧
      ∃ q : Pool s d, Image 0 q r.1.2.data ∧ Suspended q i N p ∧ q.pos s = a.pos m := by
  obtain ⟨hr,hs,_,q,g,hq,_,he⟩ := migrate_ok hb h hm hd hz
  obtain ⟨u,t,hx,hu⟩ := f
  exact ⟨hr,hs,q,g,⟨u,t,(he _ _).trans hx,hu⟩,hq⟩

theorem Suspended.read_le (f : Suspended a i N p) (h : a.Fits) :
    readCost c i (pageWidth n) + a.retireCost i ≤ 2*editLimit m c := by
  obtain ⟨u,_,hx,_⟩ := f
  obtain ⟨hi,_,hl⟩ := hit hx
  have hs := cell_end (cursorWidth c) hi
  have hu := (pos_sep a hi).trans h.bound
  have ht := retireCost_le h hi
  unfold readCost
  unfold editLimit at ht ⊢
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
