import URMExtentScan

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Memory.Frame

/-- The last position exhausts the last clock. No test of the
data bits is required, including for a zero-block program. -/
theorem scan_eq (r d c j : ℕ) (xs s : List Bool) (p : ℕ)
    (len : xs.length = c+more d r) :
    scan xs (marks c) (marks d) (marks j) s p =
      ⟨xs.reverse ++ s,marks (j+r),marks (d+r),[],p+8*xs.length+extra d r+1⟩ := by
  induction r generalizing d c j xs s p with
  | zero =>
    rw [more,add_zero] at len
    subst c
    have h := segment xs [] (marks d) (marks j) s p
    rw [List.append_nil] at h
    rw [h,scan,extra,add_zero]
  | succ r ih =>
    obtain ⟨us,vs,eq,hu,hv⟩ := split_at len
    rw [more] at hv
    cases vs with
    | nil => simp only [List.length_nil] at hv; omega
    | cons x vs =>
      have tail : vs.length = 2*d+2+more (d+1) r := by
        rw [List.length_cons] at hv
        omega
      subst xs
      subst c
      rw [segment,boundary,ih (d+1) (2*d+2) (j+1) vs _ _ tail]
      simp only [List.reverse_append,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.length_append,List.length_cons,extra]
      rw [show j+1+r = j+r.succ by omega,show d+1+r = d+r.succ by omega]
      congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.scan_eq
