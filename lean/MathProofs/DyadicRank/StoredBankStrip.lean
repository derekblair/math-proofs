import MathProofs.DyadicRank.StoredBankDirected
import MathProofs.DyadicRank.StoredHitStrip

/-! Recover both sides of each rank-one term from the coefficient
words and the very same routed panel used by interpolation. -/
noncomputable section
namespace DyadicRank.StoredBank
open Batch (bits)
open StoredHead (capacity)
open StoredHit (width)
open StoredPivot (order project mat strip cutFee)
open StoredStream (clean)
open Route (Input Panel panel)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n b q c k r : ℕ} [Fact q.Prime] {d m s : Bank} {N : Input n}

def terms (q : ℕ) (l : Finset (Fin n)) (V : Matrix l (Fin n) ℕ)
    (ids : Finset l) (C : Matrix l ids ℕ) : Hier.Strip (Fin n) (ZMod q) :=
  (order ids).map fun i =>
    (fun x => if h : x ∈ l then (C ⟨x,h⟩ i : ZMod q) else 0,fun y => (V i.val y : ZMod q))

theorem terms_eq (N : Input n) (l u : Finset (Fin n)) :
    let R := Sparse.support N l u
    let t := (StoredPivot.plan (ZMod q) R).ids
    terms q l (mat ℕ R) t (Bits.words (project (ZMod q) R t)) = strip (ZMod q) N l u := by
  dsimp only [terms,strip]
  apply List.map_congr_left
  intro i _
  apply Prod.ext
  · funext x
    by_cases h : x ∈ l <;> simp [h,Bits.words]
  · funext y
    simp [mat,apply_ite (Nat.cast : ℕ → ZMod q)]

def supply (H b q c k r : ℕ) (P : Panel n) (l : Finset (Fin n)) (d m s : Bank) :=
  let z := directed H b q c k r P l d m s
  (terms q l (entries P l) z.names z.coeff,z.mem,z.buf,z.fee)

set_option maxHeartbeats 1800000 in
theorem supply_spec (hq : q ≤ 2^b) (xs ys : List (Fin n))
    (hr : 1 ≤ r) (hk : StoredCut.rank N xs.toFinset ys.toFinset ≤ r)
    (hd : capacity N ≤ d.size)
    (hm : c+2*r*(2*r*b) ≤ m.size) (hs : k+2*r*width b c k (2*r) ≤ s.size) :
    let A := width b c k (2*r)
    let H := bits (capacity N)
    let z := supply H b q c k r (panel (clean N) xs ys).1 xs.toFinset d m s
    z.1 = strip (ZMod q) N xs.toFinset ys.toFinset ∧
      Window c (c+2*r*(2*r*b)) m z.2.1 ∧ Window k (k+2*r*A) s z.2.2.1 ∧
      z.2.2.2 ≤ cutFee q N xs.toFinset ys.toFinset * (StoredHead.rate H n+rate A b) := by
  obtain ⟨hl,hv⟩ := panel_eq N xs ys
  have hf := heads_spec q hd xs.toFinset ys.toFinset
  have hp := (StoredPivot.modular_rank (q := q) N xs.toFinset ys.toFinset).trans hk
  dsimp only [supply,directed]
  rw [hl,hv]
  obtain ⟨he,_,hc,_,hw,hu,ht⟩ := build_spec hq hf hr hp hm hs
  refine ⟨?_,hw,hu,ht.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
  rw [hc,he]
  exact terms_eq N _ _

end DyadicRank.StoredBank
