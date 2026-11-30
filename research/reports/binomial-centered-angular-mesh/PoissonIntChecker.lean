namespace AgrawalIV1
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def poissonIntCheck (j : ℕ) : Bool :=
  decide ((poissonIntBlockedRow j 10:ℤ) ≤ poissonTangentNum (39/64) 10) &&
  decide ((poissonIntBlockedRow j 32:ℤ) ≤ min (poissonTangentNum (39/64) 32) (poissonTangentNum (29/32) 32)) &&
  decide ((poissonIntBlockedRow j 56:ℤ) ≤ poissonTangentNum (29/32) 56)

theorem poissonIntCheck_sound {j : ℕ} (h : poissonIntCheck j = true) :
    (poissonIntBlockedRow j 10:ℤ) ≤ poissonTangentNum (39/64) 10 ∧
    (poissonIntBlockedRow j 32:ℤ) ≤ min (poissonTangentNum (39/64) 32) (poissonTangentNum (29/32) 32) ∧
    (poissonIntBlockedRow j 56:ℤ) ≤ poissonTangentNum (29/32) 56 := by
  unfold poissonIntCheck at h
  have h01 := (Bool.and_eq_true_iff.1 h).1
  have h2 := (Bool.and_eq_true_iff.1 h).2
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.1 h01).1,
    of_decide_eq_true (Bool.and_eq_true_iff.1 h01).2,of_decide_eq_true h2⟩

def poissonIntBatch (s n : ℕ) : Bool :=
  (List.range n).all (fun i => poissonIntCheck (s+i))

theorem poissonIntBatch_sound {s n j : ℕ} (hs : s ≤ j) (hj : j < s+n)
    (h : poissonIntBatch s n = true) : poissonIntCheck j = true := by
  have hcheck := List.all_eq_true.1 h (j-s) (List.mem_range.2 (by omega))
  simpa [Nat.add_sub_of_le hs,show s+(j-s)=j by omega] using hcheck

theorem poissonIntGuard_of_check (h : ∀ j, 1 ≤ j → j ≤ 906 → poissonIntCheck j = true) :
    PoissonIntBlockedGuard := by
  intro j hj hj' _
  exact poissonIntCheck_sound (h j hj hj')
end AgrawalIV1
