import MathProofs.DyadicRank.StoredSinkPrepare

/-! Playback accepts the cursor of the just-closed stream. Only
the generator and one forward pass precede a prime opening. -/
noncomputable section
namespace DyadicRank.StoredSink
open Radix
open StoredJet (Site)
open StoredIssue (Generator Issues ready)
open StoredPhysical (overhead query)
open StoredTraffic (Image)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b M l L G : ℕ} {W : Type} {N : Route.Input n} {u : Bank}

def feed (b M L : ℕ) (F : Generator n p W) (l : ℕ) (u : Bank) :
    Joint.Feed (Site n p) (W × Bank × Bank × Bank) :=
  fun q v =>
    let z := F q v.1
    let y := prepare L z.1 v.2.1
    let a := StoredPhysical.feed n p b M L y.pos.val z.1.k l u y.bank q v.2.2
    ⟨a.point,a.opening+(y.cost+z.2.2),(z.2.1,y.bank,a.work)⟩

theorem feed_good {ok : W → Prop} {F : Generator n p W} (w : Rows n p)
    (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hf : Issues ok N b L G F) (q : PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (ho : (16 : ZMod q.val) ≠ 0) :
    Joint.Good (ready ok n p b L) (feed b M L F l u) (fun i => entry N w i.1 i.2)
      (overhead l n M p b L (price n p L+G)) (query l n M p b L) q := by
  intro v hv
  obtain ⟨hp,hx,hg⟩ := hf q hq ho v.1 hv.1
  obtain ⟨hb,hs,hm,hc⟩ := prepare_spec (F q v.1).1 hp.2.2.1 hp.2.2.2 hv.2.1
  obtain ⟨hd,ht,he⟩ := StoredPhysical.good (N := N) (L := L) (P := (F q v.1).1)
    w hw hi hs q hq hp v.2.2 hv.2.2
  dsimp only [feed]
  rw [hm]
  exact ⟨⟨hx,hv.2.1.trans_eq hb.size.symm,hd⟩,Nat.add_le_add ht (Nat.add_le_add hc hg),he⟩

end DyadicRank.StoredSink
