import MathProofs.DyadicRank.StoredDispatchRoot
import MathProofs.DyadicRank.StoredPacketsSupply
import MathProofs.DyadicRank.StoredIssueFeed
import MathProofs.DyadicRank.StoredNetFamily

/-! Install the sparse packet source once on the enlarged graph.
Each request compiles at its own prime and relocates one shared
suffix for the entire collision recursion. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open Batch (bits)
open Route (Input)
open StoredPad (hostList)
open StoredIssue (Generator)
open MomentLocal (quota)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r : ℕ} {N : Input n} {d : Bank} {x : Work}

def space (n e : ℕ) := StoredPackets.space (n+n) (e+2*n)

def source (n e : ℕ) (d : Bank) : Source (n+n) :=
  fun _ => StoredPackets.supply (bits (space n e)) d

def packetRate (n e : ℕ) := StoredPackets.rate (bits (space n e)) (n+n)

theorem covers (a : Fin n) (hd : space n (Arena.entries N) ≤ d.size)
    (q : ℕ) [Fact q.Prime] :
    Covers (hostList N a) q (packetRate n (Arena.entries N))
      (source n (Arena.entries N) d) := by
  have he : StoredPackets.capacity (hostList N a) = space n (Arena.entries N) := by
    rw [StoredPackets.capacity,StoredPad.entries_eq,space]
  intro s t
  have h := StoredPackets.supply_spec q (he.trans_le hd) s t
  rw [he] at h
  exact h

def launch (o : Order (Fin n)) (N : Input n) (e p b r : ℕ) (d : Bank) :
    Generator n p Work × ℕ :=
  if h : 0 < n then
    let a : Fin n := ⟨0,h⟩
    let t := start (StoredPad.order o) (hostList N a) p b r (source n e d)
    let F := fun q x =>
      let v := t.1 q x
      let z := StoredNet.wrap a v.1
      (z.1,v.2.1,v.2.2+z.2)
    (F,t.2)
  else (fun _ x => (StoredPad.empty n p,x,0),0)

theorem launch_le (o : Order (Fin n)) (N : Input n) (p b r : ℕ) (d : Bank) :
    (launch o N (Arena.entries N) p b r d).2 ≤ setup (n+n) (Arena.entries N+2*n) := by
  by_cases h : 0 < n
  · rw [launch,dite_eq_left h,← StoredPad.entries_eq N ⟨0,h⟩]
    exact start_le (StoredPad.order o) (hostList N ⟨0,h⟩) p b r (source n (Arena.entries N) d)
  · rw [launch,dite_eq_right h]
    exact Nat.zero_le _

def preparation (n e h p b r Q : ℕ) :=
  4*Q*factor (n+n) (h+1) p b r (packetRate n e)

set_option maxHeartbeats 2000000 in
theorem launch_spec (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hd : space n (Arena.entries N) ≤ d.size) (q : Radix.PrimeTape.Entry)
    (hq : q.val ≤ 2^b) (hx : Ready (n+n) b r x) :
    let e := Arena.entries N
    let z := (launch o N e p b r d).1 q x
    let v := StoredNet.generate o N p b q
    z.1 = v.1 ∧ Kept (n+n) b r x z.2.1 ∧
      z.2.2 ≤ preparation n e (depth o) p b r (quota n e r p) + v.2 := by
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    let : Fact q.val.Prime := ⟨q.property⟩
    obtain ⟨he,hw,hc⟩ := start_spec (StoredPad.order o) hr hp
      (StoredPad.rank_bound o a hr ha) q hq (covers a hd q.val) hx
    rw [StoredPad.depth_order o h] at hc
    simp only [launch,StoredNet.generate,dite_eq_left h]
    rw [he]
    exact ⟨rfl,hw,Nat.add_le_add_right (hc.trans
      (Nat.mul_le_mul_right _ (StoredPad.quota_le N a hr hp))) _⟩
  · dsimp only
    rw [launch,StoredNet.generate,dite_eq_right h,dite_eq_right h]
    exact ⟨rfl,Kept.refl _ _ _ _,Nat.zero_le _⟩

end DyadicRank.StoredDispatch
