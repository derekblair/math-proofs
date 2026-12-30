import MathProofs.DyadicRank.StoredPathPlan
import MathProofs.DyadicRank.StoredDispatchGenerator

/-! Use the padded directory at every screened prime. The wrapper
adds the collision code to the same direct producer. Relocation is
retained at the reference schedule price. -/
noncomputable section
namespace DyadicRank.StoredPath
open StoredSink (Driver)
open StoredIndex (Space)
open StoredDispatch (Work Ready Kept)
open Route (Input)
open StoredPad (hostList)
open MomentLocal (quota)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r : ℕ} {N : Input n} {s : Space} {x : Work} {d : Bank}

def launch (o : Order (Fin n)) (N : Input n) (e p b r : ℕ)
    (d : Bank) (s : Space) : Plan n p :=
  if h : 0 < n then
    let a : Fin n := ⟨0,h⟩
    let t := plan (StoredPad.order o) (hostList N a) (e+2*n) p b r (source n e d) s
    let F := fun q x =>
      let v := t.atPrime q x
      let z := StoredNet.wrap a v.out.1
      Product.mk (z.1,v.out.2.1,v.out.2.2+z.2) (Driver.wrap a v.driver)
    ⟨F,t.cost⟩
  else ⟨fun _ x => ⟨(StoredPad.empty n p,x,0),Driver.empty n p⟩,0⟩

theorem launch_le (o : Order (Fin n)) (N : Input n) (p b r : ℕ) (d : Bank)
    (hs : Fits (n+n) (Arena.entries N+2*n) s) :
    (launch o N (Arena.entries N) p b r d s).cost ≤ creation (n+n) (Arena.entries N+2*n) := by
  by_cases h : 0 < n
  · rw [launch,dite_eq_left h,← StoredPad.entries_eq N ⟨0,h⟩]
    exact plan_le (StoredPad.order o) (hostList N ⟨0,h⟩) p b r (source n (Arena.entries N) d)
      (by rw [StoredPad.entries_eq]; exact hs)
  · rw [launch,dite_eq_right h]
    exact Nat.zero_le _

def preparation (n e h p b r Q : ℕ) :=
  4*Q*StoredDispatch.factor (n+n) (h+1) p b r (rateAt n e)*scale (addr n e)+
    roots (n+n) (e+2*n)

set_option maxHeartbeats 2200000 in
theorem launch_spec (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hd : StoredDispatch.space n (Arena.entries N) ≤ d.size)
    (hs : Fits (n+n) (Arena.entries N+2*n) s) (q : Entry)
    (hq : q.val ≤ 2^b) (hx : Ready (n+n) b r x) :
    let e := Arena.entries N
    let z := ((launch o N e p b r d s).atPrime q x).out
    let v := StoredNet.generate o N p b q
    z.1 = v.1 ∧ Kept (n+n) b r x z.2.1 ∧
      z.2.2 ≤ preparation n e (depth o) p b r (quota n e r p) + v.2 := by
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    let : Fact q.val.Prime := ⟨q.property⟩
    obtain ⟨he,hw,hc⟩ := plan_spec (StoredPad.order o) hr hp
      (StoredPad.rank_bound o a hr ha) q hq (covers a hd q.val)
      (s := s) (by rw [StoredPad.entries_eq]; exact hs) hx
    rw [StoredPad.depth_order o h] at hc
    have hv := Nat.mul_le_mul_right (StoredDispatch.factor (n+n) (depth o+1) p b r
      (rateAt n (Arena.entries N))) (StoredPad.quota_le N a hr hp)
    rw [StoredPad.entries_eq] at he hw hc hv
    simp only [launch,StoredNet.generate,dite_eq_left h]
    rw [he]
    exact ⟨rfl,hw,Nat.add_le_add_right (hc.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hv) _)) _⟩
  · dsimp only
    rw [launch,StoredNet.generate,dite_eq_right h,dite_eq_right h]
    exact ⟨rfl,Kept.refl _ _ _ _,Nat.zero_le _⟩

end DyadicRank.StoredPath
