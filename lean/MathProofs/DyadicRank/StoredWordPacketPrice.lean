import MathProofs.DyadicRank.StoredWordPackets

/-! Reserve one original ID width per logical scan unit. This pays
for choosing the active columns and finding their hits together. -/
noncomputable section
namespace DyadicRank.StoredStream
open Finset
open StoredPivot (active hits scanFee)
variable {I : Type} [LinearOrder I] [Fintype I] {b q n : ℕ} [Fact q.Prime]

theorem comparisons_le (q : ℕ) [Fact q.Prime] (R : I → Finset (Fin n)) :
    (stream (sorted R)).2 ≤ scanFee (ZMod q) R * width n := by
  let d := Fintype.card I
  have h : (active R).card * (2*d) ≤ ∑ j ∈ active R, (2*d+d*(hits R j).card) := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun j _ => Nat.le_add_right _ _
  refine (stream_spec R).2.trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ ((h.trans (Nat.le_add_left _ (d^2))).trans (Nat.le_add_right _ _))

theorem run_spec (hq : q ≤ 2^b) (R : I → Finset (Fin n)) :
    let a := run b q (sorted R)
    a.1.1 = (StoredPivot.run (ZMod q) R).map StoredWord.record ∧
    a.1.2 + a.2 ≤ scanFee (ZMod q) R * (StoredWord.rate b + width n) := by
  obtain ⟨he,hc⟩ := StoredWord.run_spec hq R
  dsimp only
  rw [run_eq,mul_add]
  exact ⟨he,Nat.add_le_add hc (comparisons_le q R)⟩

theorem prepared_run (b q : ℕ) (N : Route.Input n) (s t : Finset (Fin n)) (u : Finset s) :
    (run b q (fun i : u => StoredBuild.screen ((StoredBuild.prepare N).1.rows i.val.val) t)).1 =
      StoredWord.run b q (fun i : u => Sparse.support N s t i.val) := by
  rw [funext (prepared N s t u)]
  exact run_eq b q _

end DyadicRank.StoredStream
