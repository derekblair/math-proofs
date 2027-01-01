import MathProofs.DyadicRank.StoredBankHeads

/-! A routed panel with addressed support heads and packed transforms
through every merge and the shared word interpolation. -/
noncomputable section
namespace DyadicRank.StoredBank
open Batch (bits)
open StoredHead (capacity)
open StoredPivot (mat project plan room)
open StoredStream (clean)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n b q c k r : ℕ} [Fact q.Prime] {d m s : Bank} {N : Route.Input n}

def directed (H b q c k r : ℕ) (P : Route.Panel n) (l : Finset (Fin n)) (d m s : Bank) :=
  build b q c k r (heads H d (keys P l)) (entries P l) m s

set_option maxHeartbeats 1800000 in
theorem directed_spec (hq : q ≤ 2^b) (xs ys : List (Fin n))
    (hr : 1 ≤ r) (hk : StoredCut.rank N xs.toFinset ys.toFinset ≤ r)
    (hd : capacity N ≤ d.size)
    (hm : c+2*r*(2*r*b) ≤ m.size) (hs : k+2*r*StoredHit.width b c k (2*r) ≤ s.size) :
    let P := (Route.panel (clean N) xs ys).1
    let R := Sparse.support N xs.toFinset ys.toFinset
    let A := StoredHit.width b c k (2*r)
    let H := bits (capacity N)
    let z := directed H b q c k r P xs.toFinset d m s
    let v := Fintype.card xs.toFinset
    z.names = (plan (ZMod q) R).ids ∧ z.names.card ≤ r ∧
      z.coeff = Bits.words (project (ZMod q) R z.names) ∧
      z.coeff.map (Nat.cast : ℕ → ZMod q) * Pivot.rows (mat (ZMod q) R) z.names = mat (ZMod q) R ∧
      Window c (c+2*r*(2*r*b)) m z.mem ∧ Window k (k+2*r*A) s z.buf ∧
      z.fee ≤ ((Nat.clog 2 v+2)*room R r Finset.univ + v*(8*r^2)) *
        (StoredHead.rate H n+rate A b) := by
  obtain ⟨hl,hv⟩ := panel_eq N xs ys
  have hf := heads_spec q hd xs.toFinset ys.toFinset
  have hp := (StoredPivot.modular_rank (q := q) N xs.toFinset ys.toFinset).trans hk
  dsimp only [directed]
  rw [hl,hv]
  obtain ⟨he,ht,hc,hp',hw,hu,_⟩ := build_spec hq hf hr hp hm hs
  exact ⟨he,ht,hc,hp',hw,hu,bound hq hf hr hp hm hs⟩

end DyadicRank.StoredBank
