import MathProofs.DyadicRank.StoredCoeffCompile
import MathProofs.DyadicRank.StoredLayerSigned

/-! Use the new producer in the selected doubled-host field pass.
Report the tensor columns separately, even when every collision
leaf regenerates the independent program from scratch. -/
noncomputable section
namespace DyadicRank.StoredCoeff
open StoredDispatch (Work Ready)
open StoredIndex (Space)
open StoredChoice (Rates)
open StoredPad (hostList)
open MomentLocal (quota)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredLayer (issue issue_spec flowRate share selected selected_eq footprint withField leaf_le)
variable {n p b r : ℕ} {N : Route.Input n} {d : Bank} {s : Space} {x : Work}

def field (o : Order (Fin n)) (N : Route.Input n) (p L : ℕ)
    (q : Entry) (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0) (d : Bank) :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  let a := compilePass (p := p) hq ho N (StoredBuild.prepare N).1
    (depth o) o.vertices 0 (fun _ => [])
  (issue L a.flow d,a.columns)

theorem field_eq (o : Order (Fin n)) (N : Route.Input n) (p L : ℕ)
    (q : Entry) (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0) (d : Bank) :
    let P := StoredNet.builder n p b o N q
    let z := field o N p L q hq ho d
    z.1.1 = StoredSink.prepare L P d ∧ z.1.2 ≤ 5*P.k*flowRate P.k ∧ z.2 ≤ 6*P.k := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  let a := compilePass (p := p) hq ho N (StoredBuild.prepare N).1
    (depth o) o.vertices 0 (fun _ => [])
  obtain ⟨hi,hc⟩ := issue_spec L a.flow d
  exact ⟨hi,hc,a.paid⟩

theorem repeat_le {L c : ℕ} (h : c ≤ 6*share p L) : p.factorial*c ≤ 6*L := by
  have hJ : share p L*p.factorial ≤ L := Nat.div_mul_le_self _ _
  calc
    _ ≤ p.factorial*(6*share p L) := Nat.mul_le_mul_left _ h
    _ = 6*(share p L*p.factorial) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 6 hJ

set_option maxHeartbeats 2400000 in
theorem selected_spec (ρ : Rates) (o : Order (Fin n)) (h : 0 < n)
    (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.Encoded N d) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hs : StoredPath.Fits (n+n) (Arena.entries N+2*n) s)
    (q : Entry) (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0)
    (hx : Ready (n+n) b r x) (v : Bank) :
    let a : Fin n := ⟨0,h⟩
    let e := Arena.entries N
    let L := quota n e r p * StoredNet.coefficient n p b
    let J := share p L
    let P := selected o a e p b r d s q x
    let z := field (StoredPad.order o) (hostList N a) p J q hq ho v
    z.1.1 = StoredSink.prepare J P v ∧ ρ.leaf+z.1.2 ≤ (withField ρ p L).leaf ∧
      z.2 ≤ 6*J ∧ p.factorial*z.2 ≤ 6*L := by
  intro a e L J P z
  have hu : footprint P ≤ J :=
    (StoredLayer.selected_spec ρ o h hn hr hp ha hg hd hs q hq ho hx v).1
  have he : P = StoredNet.builder (n+n) p b (StoredPad.order o) (hostList N a) q :=
    selected_eq o a hr hp ha hg hd hs q hq hx
  obtain ⟨hi,hc,hv⟩ := field_eq (StoredPad.order o) (hostList N a) p J q hq ho v
  have hk : P.k ≤ J := by unfold footprint at hu; omega
  rw [he] at hk
  have hz : z.2 ≤ 6*J := hv.trans (Nat.mul_le_mul_left 6 hk)
  refine ⟨?_,leaf_le ρ hu ?_,hz,repeat_le hz⟩
  · rw [he]
    exact hi
  · rw [he]
    exact hc

end DyadicRank.StoredCoeff
