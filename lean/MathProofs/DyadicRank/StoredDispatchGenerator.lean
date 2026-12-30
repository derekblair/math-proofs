import MathProofs.DyadicRank.StoredDispatchPadded
import MathProofs.DyadicRank.StoredRawImage

/-! Read the directed input once in vertex-ID order, preserving the
original multiplicities. Retain the routed compiler, with its setup
charge outside the request loop. The price w is per emitted command. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open Route (Input)
open StoredIssue (Generator Issues)
open StoredNet (coefficient relocation)
open MomentLocal (quota)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r : ℕ} {N : Input n} {g d : Bank}

def generate (o : Order (Fin n)) (e p b r w : ℕ) (g d : Bank) : Generator n p Work × ℕ :=
  let a := StoredRaw.read n e g
  let t := launch o a.1 e p b r d
  let F := fun q x =>
    let v := t.1 q x
    (v.1,v.2.1,v.2.2+v.1.code.length*w)
  (F,a.2+t.2)

def initial (n e : ℕ) := StoredRaw.price n e + setup (n+n) (e+2*n)

theorem initial_le (o : Order (Fin n)) (p b r w : ℕ) (hg : MomentStream.Encoded N g) (d : Bank) :
    (generate o (Arena.entries N) p b r w g d).2 ≤ initial n (Arena.entries N) := by
  dsimp only [generate]
  rw [StoredRaw.read_spec hg]
  exact Nat.add_le_add_left (launch_le o N p b r d) _

def budget (n e h p b r Q w : ℕ) :=
  preparation n e h p b r Q + relocation n p b Q + Q*coefficient n p b*w

set_option maxHeartbeats 1800000 in
theorem issues (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.Encoded N g) (hd : space n (Arena.entries N) ≤ d.size) (b w : ℕ) :
    let e := Arena.entries N
    let Q := quota n e r p
    Issues (Ready (n+n) b r) N b (Q*coefficient n p b)
      (budget n e (depth o) p b r Q w) (generate o e p b r w g d).1 := by
  intro e Q q hq ho x hx
  obtain ⟨he,hw,hc⟩ := launch_spec o hr hp ha hd q hq hx
  obtain ⟨hv,ht⟩ := StoredNet.generate_spec o hn hr hp ha q hq ho
  dsimp only [generate,e]
  rw [StoredRaw.read_spec hg]
  dsimp only
  rw [he]
  exact ⟨hv,hx.next hw,Nat.add_le_add (hc.trans (Nat.add_le_add_left ht _))
    (Nat.mul_le_mul_right w hv.2.2.1)⟩

end DyadicRank.StoredDispatch
