namespace AgrawalIV1
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def poissonQuickCheck (j : ℕ) : Bool :=
  decide ((poissonFastBlockedRow j 10:ℤ) ≤ poissonTangentNum (39/64) 10) &&
  decide ((poissonFastBlockedRow j 32:ℤ) ≤ min (poissonTangentNum (39/64) 32) (poissonTangentNum (29/32) 32)) &&
  decide ((poissonFastBlockedRow j 56:ℤ) ≤ poissonTangentNum (29/32) 56)

theorem poissonQuickCheck_sound {j : ℕ} (h : poissonQuickCheck j = true) :
    (poissonFastBlockedRow j 10:ℤ) ≤ poissonTangentNum (39/64) 10 ∧
    (poissonFastBlockedRow j 32:ℤ) ≤ min (poissonTangentNum (39/64) 32) (poissonTangentNum (29/32) 32) ∧
    (poissonFastBlockedRow j 56:ℤ) ≤ poissonTangentNum (29/32) 56 := by
  unfold poissonQuickCheck at h
  have h01 := (Bool.and_eq_true_iff.1 h).1
  have h2 := (Bool.and_eq_true_iff.1 h).2
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.1 h01).1,
    of_decide_eq_true (Bool.and_eq_true_iff.1 h01).2,of_decide_eq_true h2⟩

def poissonQuickBatch (s n : ℕ) : Bool :=
  (List.range n).all (fun i => poissonQuickCheck (s+i))

theorem poissonQuickBatch_sound {s n j : ℕ} (hs : s ≤ j) (hj : j < s+n)
    (h : poissonQuickBatch s n = true) : poissonQuickCheck j = true := by
  have hcheck := List.all_eq_true.1 h (j-s) (List.mem_range.2 (by omega))
  simpa [Nat.add_sub_of_le hs,show s+(j-s)=j by omega] using hcheck

theorem poissonFastGuard_of_check (h : ∀ j, 1 ≤ j → j ≤ 906 → poissonQuickCheck j = true) :
    PoissonFastBlockedGuard := by
  intro j hj hj' _
  exact poissonQuickCheck_sound (h j hj hj')
end AgrawalIV1

namespace AgrawalIV1
theorem poisson_check_near_min : poissonQuickCheck 39=true := by decide +kernel
#print axioms poisson_check_near_min
end AgrawalIV1
