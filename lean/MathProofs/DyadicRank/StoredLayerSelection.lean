import MathProofs.DyadicRank.StoredLayerShare
import MathProofs.DyadicRank.StoredMeterIssue

/-! Identify the callee selected before the collision wrapper.
The frame and packet bank may already be dirty. The workspace
is exactly the one supplied to the metered prime request. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredDispatch (Work Ready)
open StoredIndex (Space)
open StoredPad (hostList)
open StoredMeter (generate plan)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r : ℕ} {N : Route.Input n} {d : Bank} {s : Space} {x : Work}

def selected (o : Order (Fin n)) (a : Fin n) (e p b r : ℕ) (d : Bank) (s : Space)
    (q : Entry) (x : Work) :=
  let z := plan (StoredPad.order o) (hostList (StoredRaw.read n e d).1 a)
    (e+2*n) p b r (StoredPath.source n e) s d
  (z.1.atPrime q x).out.1

theorem selected_reduction (o : Order (Fin n)) (h : 0 < n) (e p b r : ℕ)
    (d : Bank) (s : Space) (q : Entry) (x : Work) :
    ((generate o e p b r d d s).1.atPrime q x).out.1 =
      StoredPad.reduce ⟨0,h⟩ (selected o ⟨0,h⟩ e p b r d s q x) := by
  simp only [selected,generate,StoredMeter.launch,dite_eq_left h,StoredThread.wrap,StoredNet.wrap_eq]

set_option maxHeartbeats 2000000 in
theorem selected_eq (o : Order (Fin n)) (a : Fin n) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.Encoded N d) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hs : StoredPath.Fits (n+n) (Arena.entries N+2*n) s)
    (q : Entry) (hq : q.val ≤ 2^b) (hx : Ready (n+n) b r x) :
    selected o a (Arena.entries N) p b r d s q x =
      StoredNet.builder (n+n) p b (StoredPad.order o) (hostList N a) q := by
  let : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨hstack,hpacket⟩ := max_le_iff.mp hd
  obtain ⟨he,_,_⟩ := StoredMeter.plan_spec (StoredPad.order o) hr hp
    (StoredPad.rank_bound o a hr ha) q hq
    (f := StoredPath.source n (Arena.entries N)) (d := d)
    (fun _ he => StoredPath.covers a (hpacket.trans_eq he.symm) q.val)
    (s := s) (by rw [StoredPad.entries_eq]; exact hs)
    (by rw [StoredPad.entries_eq]; exact hstack) hx
  rw [StoredPad.entries_eq] at he
  dsimp only [selected]
  rw [StoredRaw.read_spec hg]
  exact he

end DyadicRank.StoredLayer
