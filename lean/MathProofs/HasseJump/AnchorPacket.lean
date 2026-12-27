import MathProofs.HasseJump.AnchorBatchSize
import MathProofs.HasseJump.AnchorRecovery
import MathProofs.HasseJump.AnchorRemainders

/-! # Reading the reports and factors for any serialization of an item family -/

namespace HasseJump.AnchorOrder.Family

variable {K m : ℕ} {E : Type} (F : Family K E) (r : E ≃ Fin m) (k D T : ℕ)

theorem packet_reports :
    Batch.reports (F.packet r k D T) =
      (List.finRange k).map fun i =>
        let p := selected k D i
        let y := F.lifted r p T
        (p,y.val.1.code.N / 2,Modulator.countTarget y % Arithmetic.modulus p) := by
  rw [Batch.reports_eq,Batch.calls,Batch.emit,← List.map_coe_finRange_eq_range]
  simp only [List.map_map,Function.comp_def] <;> rfl

theorem packet_product [Fintype E] :
    (Batch.parameters (F.packet r k D T)).2.2.prod = ∏ e, F.d e := by
  rw [← r.symm.prod_comp F.d,← Arithmetic.prod_indices]
  simp only [Batch.parameters,packet,List.map_map,Function.comp_def,row]

end HasseJump.AnchorOrder.Family
