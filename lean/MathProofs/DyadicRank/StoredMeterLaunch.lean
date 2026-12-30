import MathProofs.DyadicRank.StoredMeterPlan

/-! The padded graph has its own size, depth and raw entry count.
Use those values directly for the directory. Only the logical factor
is multiplied by four times the original quota. -/
noncomputable section
namespace DyadicRank.StoredMeter
open StoredSink (Driver)
open StoredPath (Plan source rateAt)
open StoredThread (Scratch)
open StoredIndex (Space)
open StoredDispatch (Work Ready Kept)
open Route (Input)
open StoredPad (hostList)
open MomentLocal (quota)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r : ℕ} {N : Input n} {s : Space} {x : Work} {d : Bank}

def launch (o : Order (Fin n)) (N : Input n) (e p b r : ℕ)
    (d : Bank) (s : Space) : Plan n p × Scratch :=
  if h : 0 < n then
    let a : Fin n := ⟨0,h⟩
    let t := plan (StoredPad.order o) (hostList N a) (e+2*n) p b r (source n e) s d
    (StoredThread.wrap a t.1,t.2)
  else (⟨fun _ x => ⟨(StoredPad.empty n p,x,0),Driver.empty n p⟩,0⟩,⟨d,0⟩)

theorem launch_le (o : Order (Fin n)) (N : Input n) (p b r : ℕ)
    (hs : StoredPath.Fits (n+n) (Arena.entries N+2*n) s)
    (hd : StoredThread.space n (Arena.entries N) ≤ d.size) :
    let e := Arena.entries N
    let t := launch o N e p b r d s
    t.1.cost ≤ StoredPath.creation (n+n) (e+2*n) ∧
      t.2.cost ≤ StoredThread.extra (n+n) (e+2*n) := by
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    have ht := plan_le (StoredPad.order o) (hostList N a) p b r (source n (Arena.entries N))
      (s := s) (by rw [StoredPad.entries_eq]; exact hs)
      (d := d) (by rw [StoredPad.entries_eq]; exact (max_le_iff.mp hd).1)
    rw [StoredPad.entries_eq] at ht
    dsimp only
    rw [launch,dite_eq_left h]
    exact ht
  · dsimp only
    rw [launch,dite_eq_right h]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩

def preparation (n e h p b r Q : ℕ) :=
  4*Q*StoredDispatch.factor (n+n) (h+1) p b r (rateAt n e) +
    reserve (n+n) (e+2*n) (h+1) p r + StoredPath.roots (n+n) (e+2*n)

set_option maxHeartbeats 2200000 in
theorem launch_spec (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hs : StoredPath.Fits (n+n) (Arena.entries N+2*n) s) (q : Entry)
    (hq : q.val ≤ 2^b) (hx : Ready (n+n) b r x) :
    let e := Arena.entries N
    let z := ((launch o N e p b r d s).1.atPrime q x).out
    let v := StoredNet.generate o N p b q
    z.1 = v.1 ∧ Kept (n+n) b r x z.2.1 ∧
      z.2.2 ≤ preparation n e (depth o) p b r (quota n e r p) + v.2 := by
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    let : Fact q.val.Prime := ⟨q.property⟩
    obtain ⟨hstack,hpacket⟩ := max_le_iff.mp hd
    obtain ⟨he,hw,hc⟩ := plan_spec (StoredPad.order o) hr hp
      (StoredPad.rank_bound o a hr ha) q hq
      (f := source n (Arena.entries N)) (d := d)
      (fun _ he => StoredPath.covers a (hpacket.trans_eq he.symm) q.val)
      (s := s) (by rw [StoredPad.entries_eq]; exact hs)
      (by rw [StoredPad.entries_eq]; exact hstack) hx
    rw [StoredPad.depth_order o h] at hc
    have hv := Nat.mul_le_mul_right (StoredDispatch.factor (n+n) (depth o+1) p b r
      (rateAt n (Arena.entries N))) (StoredPad.quota_le N a hr hp)
    rw [StoredPad.entries_eq] at he hw hc hv
    simp only [launch,StoredThread.wrap,StoredNet.generate,dite_eq_left h]
    rw [he]
    exact ⟨rfl,hw,Nat.add_le_add_right (hc.trans
      (Nat.add_le_add_right (Nat.add_le_add_right hv _) _)) _⟩
  · dsimp only
    rw [launch,StoredNet.generate,dite_eq_right h,dite_eq_right h]
    exact ⟨rfl,Kept.refl _ _ _ _,Nat.zero_le _⟩

end DyadicRank.StoredMeter
