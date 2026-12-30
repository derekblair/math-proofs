import MathProofs.DyadicRank.StoredWordScan

/-! Start the transform at the binary identity. Repeating neither
rows nor active columns is needed for the arithmetic bound. -/
noncomputable section
namespace DyadicRank.StoredWord
open Finset
open StoredPivot (active)
variable {I J : Type} [LinearOrder I] [LinearOrder J] {q b : ℕ} [Fact q.Prime]

def run [Fintype I] (b q : ℕ) (R : I → Finset J) :=
  scan b q R ((active R).sort (· ≤ ·)) 1

theorem run_spec [Fintype I] (hq : q ≤ 2^b) (R : I → Finset J) :
    (run b q R).1 = (StoredPivot.run (ZMod q) R).map record ∧
    (run b q R).2 ≤ StoredPivot.scanFee (ZMod q) R * rate b := by
  have ho : (1 : Matrix I I ℕ) = Bits.words (1 : Matrix I I (ZMod q)) := by
    ext i j
    simp [Bits.words,Matrix.one_apply,apply_ite ZMod.val,ZMod.val_one'' (Fact.out : q.Prime).ne_one]
  let js := (active R).sort (· ≤ ·)
  have he : js.toFinset = active R := by ext j; simp [js]
  obtain ⟨hv,hc⟩ := scan_spec hq R js 1
  rw [← List.sum_toFinset _ (show js.Nodup from sort_nodup _ _),he] at hc
  unfold run
  rw [ho]
  refine ⟨hv,hc.trans (Nat.mul_le_mul_right _ ?_)⟩
  exact Nat.add_le_add_right (Nat.le_add_left _ _) _

def keep (b q : ℕ) (R : I → Finset J) (s : Finset I) :=
  let w := run b q (fun i : s => R i.val)
  ((w.1.map StoredPivot.Step.row).toFinset.image Subtype.val,w.2)

theorem keep_spec (hq : q ≤ 2^b) (R : I → Finset J) (s : Finset I) :
    (keep b q R s).1 = StoredPivot.keep (ZMod q) R s ∧
    (keep b q R s).2 ≤ StoredPivot.batch (ZMod q) R s * rate b := by
  obtain ⟨he,hc⟩ := run_spec hq (fun i : s => R i.val)
  refine ⟨?_,hc⟩
  simp only [keep,he,StoredPivot.keep,StoredPivot.ids,List.map_map,Function.comp_def,record]
  ext x
  simp only [mem_image,List.mem_toFinset]

end DyadicRank.StoredWord
