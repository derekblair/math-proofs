import MathProofs.DyadicRank.StoredBankPlan
import MathProofs.DyadicRank.StoredWordPanel
import MathProofs.DyadicRank.StoredPivotHost

/-! Read both interfaces of the routed panel. Its lists supply
the packets and its membership bits feed the interpolation. -/
noncomputable section
namespace DyadicRank.StoredBank
open Route (Input Panel panel row)
open StoredStream (clean bit sorted)
open StoredPivot (mat project plan)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n b q c k r : ℕ} [Fact q.Prime] {m s : Bank}

def keys (P : Panel n) (l : Finset (Fin n)) (i : l) := (row P i.val).keys

def entries (P : Panel n) (l : Finset (Fin n)) : Matrix l (Fin n) ℕ :=
  Matrix.of fun i => bit P i.val

theorem panel_eq (N : Input n) (xs ys : List (Fin n)) :
    let P := (panel (clean N) xs ys).1
    let R := Sparse.support N xs.toFinset ys.toFinset
    keys P xs.toFinset = sorted R ∧ entries P xs.toFinset = mat ℕ R := by
  constructor
  · funext i
    exact (StoredStream.panel_keys N xs ys i).trans (StoredBuild.row_eq N i.val ys.toFinset)
  · ext i j
    exact StoredStream.bit_eq N xs ys i j

def cut (b q c k r : ℕ) (P : Panel n) (l : Finset (Fin n)) (m s : Bank) :=
  build b q c k r (localRows (keys P l)) (entries P l) m s

theorem cut_spec (hq : q ≤ 2^b) (N : Input n) (xs ys : List (Fin n))
    (hr : 1 ≤ r) (hk : StoredCut.rank N xs.toFinset ys.toFinset ≤ r)
    (hm : c+2*r*(2*r*b) ≤ m.size) (hs : k+2*r*StoredHit.width b c k (2*r) ≤ s.size) :
    let P := (panel (clean N) xs ys).1
    let R := Sparse.support N xs.toFinset ys.toFinset
    let A := StoredHit.width b c k (2*r)
    let z := cut b q c k r P xs.toFinset m s
    z.names = (plan (ZMod q) R).ids ∧ z.names.card ≤ r ∧
      z.coeff = Bits.words (project (ZMod q) R z.names) ∧
      z.coeff.map (Nat.cast : ℕ → ZMod q) * Pivot.rows (mat (ZMod q) R) z.names = mat (ZMod q) R ∧
      Window c (c+2*r*(2*r*b)) m z.mem ∧ Window k (k+2*r*A) s z.buf ∧
      z.fee ≤ StoredPivot.total (ZMod q) R * (StoredStream.width n+rate A b) := by
  obtain ⟨hl,hv⟩ := panel_eq N xs ys
  dsimp only [cut]
  rw [hl,hv]
  exact build_spec hq (localRows_spec q _) hr ((StoredPivot.modular_rank N _ _).trans hk) hm hs

end DyadicRank.StoredBank
