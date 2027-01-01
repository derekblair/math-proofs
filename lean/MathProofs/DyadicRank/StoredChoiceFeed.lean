import MathProofs.DyadicRank.StoredChoiceDrive
import MathProofs.DyadicRank.StoredChoicePrice

/-! Use the finite controller for the independent program selected
by the metered compiler. A zero-vertex host uses its one zero gate.
Reserve the controller bill uniformly, even for that bypass. -/
noncomputable section
namespace DyadicRank.StoredChoice
open Radix
open StoredJet (Site)
open StoredPulse (Event bound)
open StoredPath (Plan)
open StoredDispatch (Work)
open StoredMeter (generate)
open StoredIndex (Space)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p L : ℕ}

def Binding (a : Plan n p) :=
  ∀ q x, {es : List (Event n p) // Emits es (a.atPrime q x).out.1}

def binding (o : Order (Fin n)) (e p b r : ℕ) (d : Bank) (s : Space) :
    Binding (generate o e p b r d d s).1 := by
  intro q x
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    let z := StoredMeter.plan (StoredPad.order o) (StoredPad.hostList (StoredRaw.read n e d).1 a)
      (e+2*n) p b r (StoredPath.source n e) s d
    simp only [StoredMeter.generate,StoredMeter.launch,dite_eq_left h,StoredThread.wrap,StoredNet.wrap_eq]
    exact ⟨_,(stream_spec a (z.1.atPrime q x).out.1).2⟩
  · simp only [StoredMeter.generate,StoredMeter.launch,dite_eq_right h]
    exact ⟨_,.leaf _⟩

def issue (ρ : Rates) (L : ℕ) (a : Plan n p) (f : Binding a) :
    StoredIssue.Generator n p Work :=
  fun q x =>
    let z := StoredPath.reference L a q x
    (z.1,z.2.1,z.2.2+(cost z.1.k (f q x).val + bill ρ p))

theorem issue_spec (ρ : Rates) {a : Plan n p} (f : Binding a) {ok : Work → Prop}
    {N : Route.Input n} {b G : ℕ}
    (h : StoredIssue.Issues ok N b L G (StoredPath.reference L a)) :
    StoredIssue.Issues ok N b L (G+(bound L+bill ρ p)) (issue ρ L a f) := by
  intro q hq ho x hx
  obtain ⟨hv,hw,hc⟩ := h q hq ho x hx
  exact ⟨hv,hw,Nat.add_le_add hc
    (Nat.add_le_add_right ((f q x).property.cost_le hv.2.2.1 hv.2.2.2) _)⟩

def feed (ρ : Rates) (b M L : ℕ) (a : Plan n p) (f : Binding a) (l : ℕ) (u : Bank) :
    Joint.Feed (Site n p) (Work × Bank × Bank × Bank) :=
  fun q v =>
    let z := issue ρ L a f q v.1
    let y := write z.1.k L (f q v.1).val v.2.1
    let t := StoredPhysical.feed n p b M L y.pos.val z.1.k l u y.bank q v.2.2
    ⟨t.point,t.opening+(y.cost+z.2.2),(z.2.1,y.bank,t.work)⟩

theorem feed_eq (ρ : Rates) (b M L : ℕ) (a : Plan n p) (f : Binding a) (l : ℕ) (u : Bank) :
    feed ρ b M L a f l u = StoredSink.feed b M L (issue ρ L a f) l u := by
  funext q v
  dsimp only [feed,StoredSink.feed,issue,StoredPath.reference]
  rw [(f q v.1).property.write_eq]

end DyadicRank.StoredChoice
