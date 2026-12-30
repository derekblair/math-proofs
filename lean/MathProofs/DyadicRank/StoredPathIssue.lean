import MathProofs.DyadicRank.StoredPathLaunch
import MathProofs.DyadicRank.StoredSinkLinksBudget
import MathProofs.DyadicRank.StoredSinkSigned

/-! The implementation closes its own producer. The generic source
theorem sees the same bank, cursor, fee and compiler workspace. The
extra map allowance is uniform, so no trace length scan is needed. -/
noncomputable section
namespace DyadicRank.StoredPath
open Radix
open StoredSink (Driver)
open StoredSink.Links (layers)
open StoredJet (Site)
open StoredIssue (Generator Issues)
open StoredDispatch (Work Ready)
open StoredIndex (Space)
open MomentLocal (quota)
open StoredNet (coefficient relocation)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r : ℕ} {N : Route.Input n} {g d : Bank} {s : Space}

def generate (o : Order (Fin n)) (e p b r : ℕ) (g d : Bank) (s : Space) : Plan n p :=
  let a := StoredRaw.read n e g
  let z := launch o a.1 e p b r d s
  ⟨z.atPrime,a.2+z.cost⟩

def initial (n e : ℕ) := StoredRaw.price n e + creation (n+n) (e+2*n)

theorem initial_le (o : Order (Fin n)) (p b r : ℕ) (hg : MomentStream.Encoded N g)
    (d : Bank) (hs : Fits (n+n) (Arena.entries N+2*n) s) :
    (generate o (Arena.entries N) p b r g d s).cost ≤ initial n (Arena.entries N) := by
  dsimp only [generate]
  rw [StoredRaw.read_spec hg]
  exact Nat.add_le_add_left (launch_le o N p b r d hs) _

def wiring (n p L : ℕ) := layers p*(L*3)*StoredSink.Links.rate (n+n) p L

def reference (L : ℕ) (a : Plan n p) : Generator n p Work := fun q x =>
  let t := (a.atPrime q x).out
  (t.1,t.2.1,t.2.2+wiring n p L)

def feed (b M L : ℕ) (a : Plan n p) (l : ℕ) (u : Bank) :
    Joint.Feed (Site n p) (Work × Bank × Bank × Bank) :=
  fun q v =>
    let z := a.atPrime q v.1
    let y := Driver.close L (P := z.out.1) z.driver v.2.1
    let t := StoredPhysical.feed n p b M L y.pos.val z.out.1.k l u y.bank q v.2.2
    ⟨t.point,t.opening+(y.cost+(z.out.2.2+wiring n p L)),(z.out.2.1,y.bank,t.work)⟩

theorem feed_eq (b M L : ℕ) (a : Plan n p) (l : ℕ) (u : Bank) :
    feed b M L a l u = StoredSink.feed b M L (reference L a) l u := by
  funext q v
  dsimp only [feed,StoredSink.feed,reference]
  rw [Driver.close_eq]

def budget (n e h p b r Q : ℕ) :=
  preparation n e h p b r Q + relocation n p b Q + wiring n p (Q*coefficient n p b)

set_option maxHeartbeats 1800000 in
theorem issues (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.Encoded N g) (hd : StoredDispatch.space n (Arena.entries N) ≤ d.size)
    (hs : Fits (n+n) (Arena.entries N+2*n) s) (b : ℕ) :
    let e := Arena.entries N
    let Q := quota n e r p
    let L := Q*coefficient n p b
    Issues (Ready (n+n) b r) N b L (budget n e (depth o) p b r Q)
      (reference L (generate o e p b r g d s)) := by
  intro e Q L q hq ho x hx
  obtain ⟨he,hw,hc⟩ := launch_spec o hr hp ha hd hs q hq hx
  obtain ⟨hv,ht⟩ := StoredNet.generate_spec o hn hr hp ha q hq ho
  dsimp only [reference,generate,e]
  rw [StoredRaw.read_spec hg]
  dsimp only
  rw [he]
  exact ⟨hv,hx.next hw,Nat.add_le_add_right (hc.trans (Nat.add_le_add_left ht _)) _⟩

end DyadicRank.StoredPath
