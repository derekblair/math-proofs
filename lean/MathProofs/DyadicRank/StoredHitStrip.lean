import MathProofs.DyadicRank.StoredHitPlan
import MathProofs.DyadicRank.StoredPivotHost

/-! Feed the ordered original identifiers and reconstructed coefficients
to the strip supplier. The rank promise is on the rational cut. -/
noncomputable section
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (order project mat strip cutFee)
open Sparse (support)
variable {n b q c k r : ℕ} [Fact q.Prime] {m s : Bank}

def terms (l : Finset (Fin n)) (R : l → Finset (Fin n)) (ids : Finset l)
    (C : Matrix l ids (ZMod q)) :=
  (order ids).map fun i =>
    (fun x => if h : x ∈ l then C ⟨x,h⟩ i else 0, fun y => mat (ZMod q) R i.val y)

def panel (b q c k r : ℕ) [Fact q.Prime] (N : Fin n → List (Fin n))
    (l u : Finset (Fin n)) (m s : Bank) :=
  let R := support N l u
  let z := build b q c k r R m s
  let v := terms l R z.names z.coeff
  (v,z.mem,z.buf,z.fee)

set_option maxHeartbeats 1600000 in
theorem panel_spec (hq : q ≤ 2^b) (N : Fin n → List (Fin n)) (l u : Finset (Fin n))
    (hr : 1 ≤ r) (hk : StoredCut.rank N l u ≤ r)
    (hm : c+2*r*(2*r*b) ≤ m.size) (hs : k+2*r*width b c k (2*r) ≤ s.size) :
    let A := width b c k (2*r)
    let z := panel b q c k r N l u m s
    z.1 = strip (ZMod q) N l u ∧
      Window c (c+2*r*(2*r*b)) m z.2.1 ∧ Window k (k+2*r*A) s z.2.2.1 ∧
      z.2.2.2 ≤ cutFee q N l u * rate A b := by
  let R := support N l u
  let z := build b q c k r R m s
  obtain ⟨he,_,hp,_,hw,hv,hf,_⟩ :=
    build_spec hq R hr ((StoredPivot.modular_rank N l u).trans hk) hm hs
  refine ⟨?_,hw,hv,hf.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
  change terms l R z.names z.coeff = _
  rw [hp,he]
  rfl

end DyadicRank.StoredHit
