import MathProofs.DyadicRank.StoredOffsetPlan

/-! Feed playback from the returned stack writer. The seed contents
are immaterial. All slots that will be read are first overwritten.
Retain the earlier local wiring reserve, in particular for call ports. -/
noncomputable section
namespace DyadicRank.StoredOffset
open Radix
open StoredJet (Site Program)
open StoredPath (Plan)
open StoredSink.Links (layers)
open StoredDispatch (Work)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p : ℕ}

def feed (b M L : ℕ) (a : Plan n p) (f : Binding a) (l : ℕ) (u : Bank) :
    Joint.Feed (Site n p) (Work × Bank × Bank × Bank) :=
  fun q v =>
    let z := (a.atPrime q v.1).out
    let w := f q v.1
    let y := (write w L v.2.1 (fun _ => ⟨0,Nat.two_pow_pos _⟩)).1
    let t := StoredPhysical.feed n p b M L y.pos.val z.1.k l u y.bank q v.2.2
    ⟨t.point,t.opening+(y.cost+(z.2.2+StoredPath.wiring n p L+overhead w)),(z.2.1,y.bank,t.work)⟩

theorem feed_eq (b M L : ℕ) (a : Plan n p) (f : Binding a) (l : ℕ) (u : Bank) :
    feed b M L a f l u = StoredSink.feed b M L (issue L a f) l u := by
  funext q v
  dsimp only [feed,StoredSink.feed,issue,StoredPath.reference]
  rw [write_eq,Tree.close_eq]

end DyadicRank.StoredOffset
