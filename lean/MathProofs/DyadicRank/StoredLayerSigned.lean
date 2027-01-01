import MathProofs.DyadicRank.StoredLayerSelection

/-! The signed run can reserve one field pass per collision
leaf. The local pass agrees with the selected independent image
before the separate relocation into each private file. No extra
physical bank is allocated by this accounting lemma. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredDispatch (Work Ready)
open StoredIndex (Space)
open StoredChoice (Rates)
open StoredPad (hostList)
open MomentLocal (quota)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r : ℕ} {N : Route.Input n} {d : Bank} {s : Space} {x : Work}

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
    let z := field (StoredPad.order o) (hostList N a) p b J q v
    footprint P ≤ J ∧ z.1 = StoredSink.prepare J P v ∧
      ρ.leaf+z.2 ≤ (withField ρ p L).leaf := by
  intro a e L J P z
  obtain ⟨hv,_,_⟩ := StoredMeter.issues o hn hr hp ha hg hd hs b q hq ho x hx
  have hl : ((StoredMeter.generate o e p b r d d s).1.atPrime q x).out.1.code.length ≤ L :=
    hv.2.2.1
  rw [selected_reduction o h] at hl
  have hu : footprint P ≤ J := call_share a P hl
  have he : P = StoredNet.builder (n+n) p b (StoredPad.order o) (hostList N a) q :=
    selected_eq o a hr hp ha hg hd hs q hq hx
  obtain ⟨hi,hc⟩ := field_eq (StoredPad.order o) (hostList N a) p b J q v
  refine ⟨hu,?_,leaf_le ρ hu ?_⟩
  · rw [he]
    exact hi
  · rw [he]
    exact hc

end DyadicRank.StoredLayer
