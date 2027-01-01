import HasseEdgeWriteDecode
import HasseEdgeWriteEntries
import HasseEdgeWriteWidth

/-! Combine the elementary charges. Width w omits the sign bit, so the
three interpolation checks use signed widths one, two and three. No
assumption that the sample entries fit at these widths is needed. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open Write
set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private theorem rhs_one : (∑ q, rhs 0 q) = 1096242 := by
  rw [← List.sum_ofFn]
  decide +kernel

private theorem rhs_two : (∑ q, rhs 1 q) = 1473633 := by
  rw [← List.sum_ofFn]
  decide +kernel

private theorem rhs_three : (∑ q, rhs 2 q) = 1878408 := by
  rw [← List.sum_ofFn]
  decide +kernel

private theorem common_samples :
    common 0 = 1164539376 ∧ common 1 = 1165263351 ∧ common 2 = 1166020758 := by
  simp only [common, address_rates.2.1, address_rates.2.2, ordinary_samples.1,
    ordinary_samples.2.1, ordinary_samples.2.2, rhs_one, rhs_two, rhs_three]
  decide

private theorem common_price (w : ℕ) :
    common w = 16716*(w+1)^2 + 673827*(w+1) + 1163848833 := by
  have h := common_quad w
  rw [common_samples.1, common_samples.2.1, common_samples.2.2] at h
  ring_nf at h ⊢
  omega

/-- Total cost of writing all 168 pairs of Cramer tables on the first
advance, including address tests on unchanged columns. -/
theorem edge_writers_price (w : ℕ) :
    edgeWriters w = 2808288*(w+1)^2 + 113202936*(w+1) + 201832840440 := by
  rw [split_total, address_rates.1, common_price]
  ring

end HasseCounting.Stack.SampleSweep.Segment
