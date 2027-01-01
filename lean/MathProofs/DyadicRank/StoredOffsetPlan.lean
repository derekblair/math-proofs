import MathProofs.DyadicRank.StoredOffsetTraffic
import MathProofs.DyadicRank.StoredMeterIssue

/-! Use the padded producer selected by the directory compiler at
this prime. A zero-vertex host has one leaf and no shift to apply.
The output type records the actual program, including its file size. -/
noncomputable section
namespace DyadicRank.StoredOffset
open Batch (bits)
open StoredPath (Plan)
open StoredSink (Driver)
open StoredSink.Links (layers)
open StoredJet (Program)
open StoredIndex (Space)
open StoredDispatch (Work)
open StoredMeter (generate)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p L : ℕ} {P : Program n p}

def Binding (a : Plan n p) :=
  ∀ q x, Built (a.atPrime q x).out.1 (layers p)

def binding (o : Order (Fin n)) (e p b r : ℕ) (d : Bank) (s : Space) :
    Binding (generate o e p b r d d s).1 := by
  intro q x
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    let z := StoredMeter.plan (StoredPad.order o) (StoredPad.hostList (StoredRaw.read n e d).1 a)
      (e+2*n) p b r (StoredPath.source n e) s d
    simp only [generate,StoredMeter.launch,dite_eq_left h,StoredThread.wrap,StoredNet.wrap_eq]
    exact reduce a (z.1.atPrime q x).driver
  · simp only [generate,StoredMeter.launch,dite_eq_right h]
    exact ⟨.leaf (Driver.empty n p),layers_pos p⟩

def overhead (v : Built P (layers p)) :=
  v.val.cost (root P.k) + v.val.transfers*bits P.k

def bound (L : ℕ) := allowance L + 3*L*bits L

theorem overhead_le (v : Built P (layers p)) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    overhead v ≤ bound L :=
  Nat.add_le_add (v.val.cost_le hl hk) (Nat.mul_le_mul
    (v.val.transfers_le.trans (Nat.mul_le_mul_left _ hl)) (Batch.bits_mono (by omega)))

def issue (L : ℕ) (a : Plan n p) (f : Binding a) : StoredIssue.Generator n p Work :=
  fun q x =>
    let z := StoredPath.reference L a q x
    (z.1,z.2.1,z.2.2+overhead (f q x))

theorem issue_spec {a : Plan n p} (f : Binding a) {ok : Work → Prop}
    {N : Route.Input n} {b G : ℕ}
    (h : StoredIssue.Issues ok N b L G (StoredPath.reference L a)) :
    StoredIssue.Issues ok N b L (G+bound L) (issue L a f) := by
  intro q hq ho x hx
  obtain ⟨hv,hw,hc⟩ := h q hq ho x hx
  exact ⟨hv,hw,Nat.add_le_add hc (overhead_le (f q x) hv.2.2.1 hv.2.2.2)⟩

end DyadicRank.StoredOffset
