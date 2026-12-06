import C8FastChartBank
import C8RegularPairedData

namespace C8Skeleton.ContactMask

/-- Check graph identity with logarithmic tree lookup. Numeric summaries
are matched by the full graph, not only the claimed chart index. -/
def alignFourRows (t : ChartTree) : Nat → List PairedRowData → Bool
  | _, [] => true
  | n, r :: rest => (t.lookup n == some r.chart) && alignFourRows t (n+1) rest

theorem alignFourRows_sound (t : ChartTree) (valid : t.valid = true)
    (n : Nat) (rs : List PairedRowData) (ok : alignFourRows t n rs = true)
    (j : Nat) (r : PairedRowData) (entry : rs[j]? = some r) :
    t.rows[n+j]? = some r.chart := by
  induction rs generalizing n j with
  | nil => simp at entry
  | cons x xs ih =>
    simp only [alignFourRows, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨hx,hxs⟩ := ok
    cases j with
    | zero =>
      have e : x = r := by simpa using entry
      subst r
      simpa only [Nat.add_zero, t.lookup_eq valid] using hx
    | succ j =>
      have e : xs[j]? = some r := by simpa using entry
      rw [show n + (j+1) = n+1+j by omega]
      exact ih (n+1) hxs j e

#print axioms alignFourRows_sound
end C8Skeleton.ContactMask
