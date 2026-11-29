import VI5BalanceData
namespace VI5Balance
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem catalogue_cardinality : types.size = 49 ∧ allRows.length = 799 := by
  decide +kernel
theorem listed_counts_balanced : allRows.all (fun r =>
    r.total > 0 && r.total <= 3*r.oriented && 3*r.oriented <= 2*r.total) = true := by
  decide +kernel
theorem first_row_certificate : (rows0.take 1).all (check types) = true := by
  decide +kernel
theorem all_rows_certificate : allRows.all (check types) = true := by
  native_decide
#print axioms catalogue_cardinality
#print axioms listed_counts_balanced
#print axioms first_row_certificate
#print axioms all_rows_certificate
end VI5Balance
