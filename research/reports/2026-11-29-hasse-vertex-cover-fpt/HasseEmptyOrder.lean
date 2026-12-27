import HasseStage

/-! When the greedy cover is empty, there is one order, one type and
one word before labelling. Use the count on the original input to
identify that word coefficient without running an interpolation. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Odometer

theorem emptyCore_iff (I : Input) :
    (Exec.core I).length = 0 ↔ hasCoverAtMost I 0 := by
  rw [(Exec.core_perm I).length_eq, Finset.length_toList]
  constructor
  · intro h
    rw [chosen, Finset.card_map] at h
    exact ⟨selected I, selected_cover I, h.le⟩
  · intro hk
    exact Nat.eq_zero_of_le_zero (chosen_le hk)

/-- A true comparison in a finite poset starts with a Hasse edge.
An empty greedy cover rules out every such comparison. -/
theorem emptyCore_count (I : Input) (h : (Exec.core I).length = 0) :
    count I = I.n.factorial := by
  classical
  have empty : chosen I = ∅ := by
    rw [(Exec.core_perm I).length_eq, Finset.length_toList] at h
    exact Finset.card_eq_zero.mp h
  have allRanks : ∀ e, linearExtension I e := by
    intro e i j hij
    have lt : (⟨i⟩ : Vertex I) < ⟨j⟩ := hij
    obtain ⟨_, edge, _⟩ := exists_covBy_le_of_lt lt
    have hit := chosen_cover I edge
    simp [empty] at hit
  have full : Finset.univ.filter (linearExtension I) = Finset.univ :=
    Finset.filter_eq_self.mpr (fun e _ => allRanks e)
  unfold count
  rw [full]
  simp [Fintype.card_perm]

theorem emptyCore_census (I : Input) (j : ℕ) (h : (Exec.core I).length = 0) :
    Loop.roundCensus I j = [I.n] := by
  have len := Loop.length_roundCensus I j
  rw [h] at len
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp len
  have mass := Loop.sum_roundCensus I j
  rw [ha, List.sum_singleton] at mass
  rw [ha, mass]

/-- The unique term is n!. Its census contributes all of that
factorial, including for n = 0, so the remaining coefficient is one. -/
theorem emptyCore_coefficient (I : Input) (j : ℕ) (hj : j < Loop.rounds I)
    (hv : Loop.valid I j = true) (h : (Exec.core I).length = 0) :
    Cons.interpNat (pick (Exec.core I) (Loop.tuple I j)) = 1 := by
  have rounds : Loop.rounds I = 1 := by simp [Loop.rounds, h]
  have zero : j = 0 := by omega
  subst j
  have term := Ctrl.terms_eq I
  rw [rounds, Finset.sum_range_one, ite_eq_left hv, emptyCore_count I h] at term
  have eq := Cons.fixedNat_int (pick (Exec.core I) (Loop.tuple I 0))
  rw [term, ← Term.factProd_round I 0, emptyCore_census I 0 h] at eq
  simp only [Arith.factProd, List.map_singleton, List.prod_singleton] at eq
  have nz : (I.n.factorial : ℤ) ≠ 0 := by positivity
  have one := mul_right_cancel₀ nz (eq.symm.trans (one_mul (I.n.factorial : ℤ)).symm)
  exact_mod_cast one

end HasseCounting.Stack.SampleSweep
