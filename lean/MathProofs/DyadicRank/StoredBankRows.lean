import MathProofs.DyadicRank.StoredBankRun

/-! The row cursors choose all keys and flags. A batch fed by the
routed supports returns the original pivot names and normalized words. -/
noncomputable section
namespace DyadicRank.StoredBank
open StoredHit (Fits)
open StoredPivot (scanFee)
open StoredStream (sorted indexed width)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [LinearOrder I] [Fintype I] {n A b q c k : ℕ}
variable [Fact q.Prime] {m s : Bank}

def rows (A b q c k : ℕ) (L : I → List (Fin n)) (m s : Bank) :=
  let a := indexed L
  let z := run A b q c k a.1 m s
  { z with fee := a.2+z.fee }

theorem rows_spec (hq : q ≤ 2^b) (R : I → Finset (Fin n))
    (h : Fits A b c k (Fintype.card I) m s) :
    let z := rows A b q c k (sorted R) m s
    let d := Fintype.card I
    z.steps = (StoredPivot.run (ZMod q) R).map StoredWord.record ∧
      Window c (c+d*(d*b)) m z.mem ∧ Window k (k+d*A) s z.buf ∧
      z.fee ≤ scanFee (ZMod q) R * (width n + rate A b) := by
  have he : (indexed (sorted R)).1 =
      ((StoredPivot.active R).sort (· ≤ ·)).map (StoredStream.packet R) := by
    rw [StoredStream.indexed_eq]
    exact (StoredStream.stream_spec R).1
  obtain ⟨ht,hw,hu,hf⟩ := run_spec hq R h
  simp only [rows,he,Nat.mul_add]
  exact ⟨ht,hw,hu,Nat.add_le_add (StoredStream.indexed_le q R) hf⟩

theorem routed (hq : q ≤ 2^b) (N : Route.Input n) (l t : Finset (Fin n)) (u : Finset l)
    (h : Fits A b c k (Fintype.card u) m s) :
    let R := fun i : u => Sparse.support N l t i.val
    let z := rows A b q c k (fun i : u =>
      StoredBuild.screen ((StoredBuild.prepare N).1.rows i.val.val) t) m s
    z.steps = (StoredPivot.run (ZMod q) R).map StoredWord.record ∧
      z.fee ≤ (3*u.card*Sparse.mass (Sparse.support N l t) u+4*u.card^3)*(width n+rate A b) := by
  let R := fun i : u => Sparse.support N l t i.val
  obtain ⟨he,_,_,hf⟩ := rows_spec hq R h
  have hm : Sparse.mass R Finset.univ = Sparse.mass (Sparse.support N l t) u :=
    Finset.sum_attach u (fun i => (Sparse.support N l t i).card)
  have hb := StoredPivot.scan_bound (ZMod q) R
  dsimp only at hb
  rw [Fintype.card_coe,hm] at hb
  dsimp only
  rw [funext (StoredStream.prepared N l t u)]
  exact ⟨he,hf.trans (Nat.mul_le_mul_right _ hb)⟩

end DyadicRank.StoredBank
