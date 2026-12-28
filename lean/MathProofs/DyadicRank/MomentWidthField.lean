import MathProofs.DyadicRank.MomentWidthLeaf
import MathProofs.DyadicRank.MomentWidthTable

/-! At each survivor arity retain the same multiplicity as the
field recurrence. The scalar work still pays for every subtraction. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Route (height)

def pathsPrice (h b u α m p : ℕ) :=
  let B := grid h b
  setup h B+((2+m)*WordSieve.inputPrice b u 1+leaf h B α m m p)

def injectPrice (h b u α p : ℕ) :=
  let B := grid h b
  let z := (2+p)*WordSieve.inputPrice b u 1+WordSieve.price b 1 p
  let calls := WordSieve.leafSum p (fun j => leaf h B α 1 j j)
  setup h B+(z+calls)+3*Sieve.overheadCost 1 p*(b+α+1)

theorem scalar_mono {b B : ℕ} (hb : b ≤ B) (p : ℕ) :
    WordSieve.price b 1 p ≤ WordSieve.price B 1 p := by
  induction p with
  | zero => exact le_rfl
  | succ p ih =>
    simp only [WordSieve.price,Bits.productCost,WordSieve.addCost]
    gcongr

theorem convert_mono {b B : ℕ} (hb : b ≤ B) (M : ℕ) :
    WordSieve.rowColumns 1 b M ≤ WordSieve.inputPrice B (bits M) 1 := by
  unfold WordSieve.rowColumns WordSieve.inputPrice Batch.bits
  gcongr

theorem paths_bound (n M α m p : ℕ) {b B : ℕ} (hb : b ≤ B) :
    MomentGrid.pathsRow n (height n) b M α m p ≤ pathsPrice (bits n) B (bits M) α m p := by
  have hg := grid_digits (show bits n ≤ bits n+3 by omega) hb
  exact Nat.add_le_add (search_bound (le_refl (bits n)) hg)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (convert_mono hb M)) (leaf_bound n α m m p hg))

theorem inject_bound (n M α p : ℕ) {b B : ℕ} (hb : b ≤ B) :
    MomentGrid.injectRow n (height n) b M α p ≤ injectPrice (bits n) B (bits M) α p := by
  have hg := grid_digits (show bits n ≤ bits n+3 by omega) hb
  have hc := MomentGrid.leafSum_scale p 1
    (fun j => MomentGrid.leafRow n (height n) (MomentGrid.bits n b) α 1 j j)
    (fun j => leaf (bits n) (grid (bits n) B) α 1 j j)
    (fun j _ => by rw [one_mul]; exact leaf_bound n α 1 j j hg)
  rw [one_mul] at hc
  have hs := Nat.add_le_add (Nat.mul_le_mul_left (2+p) (convert_mono hb M)) (scalar_mono hb p)
  exact Nat.add_le_add (Nat.add_le_add (search_bound (le_refl (bits n)) hg)
    (Nat.add_le_add hs hc))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add_right hb α)))

end DyadicRank.MomentWidth
