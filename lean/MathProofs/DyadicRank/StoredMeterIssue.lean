import MathProofs.DyadicRank.StoredMeterLaunch

/-! Start from the encoded lists, retaining both the producer interface
and the source writer. The directory adds a charge at each prime. The
shared packet and frame bank incurs the frame charge only once. -/
noncomputable section
namespace DyadicRank.StoredMeter
open StoredPath (Plan reference)
open StoredThread (Scratch)
open StoredIssue (Issues)
open StoredDispatch (Ready)
open StoredIndex (Space)
open MomentLocal (quota)
open StoredNet (coefficient relocation)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r : ℕ} {N : Route.Input n} {g d : Bank} {s : Space}

def generate (o : Order (Fin n)) (e p b r : ℕ) (g d : Bank) (s : Space) :
    Plan n p × Scratch :=
  let a := StoredRaw.read n e g
  let z := launch o a.1 e p b r d s
  (⟨z.1.atPrime,a.2+z.1.cost⟩,z.2)

def initial (n e : ℕ) := StoredPath.initial n e + StoredThread.extra (n+n) (e+2*n)

theorem initial_le (o : Order (Fin n)) (p b r : ℕ) (hg : MomentStream.Encoded N g)
    (hs : StoredPath.Fits (n+n) (Arena.entries N+2*n) s)
    (hd : StoredThread.space n (Arena.entries N) ≤ d.size) :
    let e := Arena.entries N
    let z := generate o e p b r g d s
    z.1.cost + z.2.cost ≤ initial n e := by
  obtain ⟨hc,ht⟩ := launch_le o N p b r hs hd
  dsimp only [generate]
  rw [StoredRaw.read_spec hg]
  exact Nat.add_le_add (Nat.add_le_add_left hc _) ht

def budget (n e h p b r Q : ℕ) :=
  preparation n e h p b r Q + relocation n p b Q + StoredPath.wiring n p (Q*coefficient n p b)

set_option maxHeartbeats 1800000 in
theorem issues (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.Encoded N g) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hs : StoredPath.Fits (n+n) (Arena.entries N+2*n) s) (b : ℕ) :
    let e := Arena.entries N
    let Q := quota n e r p
    let L := Q*coefficient n p b
    Issues (Ready (n+n) b r) N b L (budget n e (depth o) p b r Q)
      (reference L (generate o e p b r g d s).1) := by
  intro e Q L q hq ho x hx
  obtain ⟨he,hw,hc⟩ := launch_spec o hr hp ha hd hs q hq hx
  obtain ⟨hv,ht⟩ := StoredNet.generate_spec o hn hr hp ha q hq ho
  dsimp only [reference,generate,e]
  rw [StoredRaw.read_spec hg]
  dsimp only
  rw [he]
  exact ⟨hv,hx.next hw,Nat.add_le_add_right (hc.trans (Nat.add_le_add_left ht _)) _⟩

end DyadicRank.StoredMeter
