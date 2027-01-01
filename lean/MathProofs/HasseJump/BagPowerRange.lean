import MathProofs.HasseJump.BagPowers

/-! # Which families admit one fixed exponent for the exact branch? -/

namespace HasseJump.Frontier.Exact.Power
open HasseTreedepth Param
open Transfer.Traversal hiding solve solve_eq solve_time fpt_solve

def region (d : ℕ) (P : Poset) :=
  let w := treewidth (HasseAdj P.code.rel)
  3^P.code.N ≤ (w+2)^(d*(w+1))

theorem region_exact (d : ℕ) (P : Poset) (h : region d P) :
    active d P = true ∧ solve d P = optimal P := by
  let w := treewidth (HasseAdj P.code.rel)
  let i := universeIndex (floorGuess w)
  have hw := (floor_iff w (floorGuess w)).mp le_rfl
  have hi : w+2 ≤ i := by unfold i universeIndex; omega
  have step : (w+2)^(w+1) ≤ (i+4)^(2*i+4) :=
    (Nat.pow_le_pow_left (by omega : w+2 ≤ i+4) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  apply exact_of_width
  change 3^P.code.N ≤ (w+2)^(d*(w+1)) at h
  rw [Nat.mul_comm d,pow_mul] at h
  exact h.trans (Nat.pow_le_pow_left step d)

theorem active_region (d : ℕ) (P : Poset) (h : active d P = true) :
    region (73*d) P := by
  let w := treewidth (HasseAdj P.code.rel)
  have le : Q (universeIndex (guess P.code)) ≤ (w+2)^(73*(w+1)) :=
    (guess_budget P).1.trans ((Nat.le_succ _).trans (width_factor w))
  have bound := ((gate_iff d P.code.N (guess P.code)).mp h).trans
    (Nat.pow_le_pow_left le d)
  change 3^P.code.N ≤ (w+2)^(73*d*(w+1))
  rw [show 73*d*(w+1) = 73*(w+1)*d by ring,pow_mul]
  exact bound

/-- This characterizes the gate, not the optimum of a fallback report. -/
theorem uniform_iff (A : Poset → Prop) :
    (∃ d, ∀ P, A P → active d P = true) ↔ ∃ c, ∀ P, A P → region c P := by
  constructor
  · rintro ⟨d,all⟩
    exact ⟨73*d,fun P h => active_region d P (all P h)⟩
  · rintro ⟨c,all⟩
    exact ⟨c,fun P h => (region_exact c P (all P h)).1⟩

theorem monotone {a b : ℕ} (le : a ≤ b) (P : Poset) (h : active a P = true) :
    active b P = true ∧ solve b P = solve a P := by
  have hb : active b P = true := (gate_iff _ _ _).mpr
    (((gate_iff a P.code.N (guess P.code)).mp h).trans
      (Nat.pow_le_pow_right (by unfold Q; positivity) le))
  exact ⟨hb,by rw [solve_eq,solve_eq,h,hb]⟩

end HasseJump.Frontier.Exact.Power
