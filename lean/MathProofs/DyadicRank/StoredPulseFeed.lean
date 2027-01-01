import MathProofs.DyadicRank.StoredPulseCost

/-! Charge the event stream of the actual producer selected at
each prime. Reuse the metered compiler and its allowance for local
ports. Playback sees the new writer's bank and exclusive cursor. -/
noncomputable section
namespace DyadicRank.StoredPulse
open Radix
open StoredJet (Site)
open StoredPath (Plan)
open StoredOffset (Binding Tree)
open StoredDispatch (Work)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p L : ℕ}

def issue (L : ℕ) (a : Plan n p) (f : Binding a) : StoredIssue.Generator n p Work :=
  fun q x =>
    let z := StoredPath.reference L a q x
    (z.1,z.2.1,z.2.2+overhead (f q x).val)

theorem issue_spec {a : Plan n p} (f : Binding a) {ok : Work → Prop}
    {N : Route.Input n} {b G : ℕ}
    (h : StoredIssue.Issues ok N b L G (StoredPath.reference L a)) :
    StoredIssue.Issues ok N b L (G+bound L) (issue L a f) := by
  intro q hq ho x hx
  obtain ⟨hv,hw,hc⟩ := h q hq ho x hx
  exact ⟨hv,hw,Nat.add_le_add hc (overhead_le (f q x).val hv.2.2.1 hv.2.2.2)⟩

def feed (b M L : ℕ) (a : Plan n p) (f : Binding a) (l : ℕ) (u : Bank) :
    Joint.Feed (Site n p) (Work × Bank × Bank × Bank) :=
  fun q v =>
    let z := (a.atPrime q v.1).out
    let w := (f q v.1).val
    let y := write w L v.2.1
    let t := StoredPhysical.feed n p b M L y.pos.val z.1.k l u y.bank q v.2.2
    ⟨t.point,t.opening+(y.cost+(z.2.2+StoredPath.wiring n p L+overhead w)),(z.2.1,y.bank,t.work)⟩

theorem feed_eq (b M L : ℕ) (a : Plan n p) (f : Binding a) (l : ℕ) (u : Bank) :
    feed b M L a f l u = StoredSink.feed b M L (issue L a f) l u := by
  funext q v
  dsimp only [feed,StoredSink.feed,issue,StoredPath.reference]
  rw [write_eq,Tree.close_eq]

end DyadicRank.StoredPulse
