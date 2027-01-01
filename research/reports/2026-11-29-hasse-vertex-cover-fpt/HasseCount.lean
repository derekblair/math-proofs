import HasseGreedy

/-! Complete algebraic correctness on the exact input type.
Neither a cover nor a genericity certificate is supplied as input. -/
namespace HasseCounting
open HasseVertexCoverFPT CoMoMCoefficientGrowth

noncomputable def answer (I : Input) := orderedSolve (chosen I)

theorem answer_exact (I : Input) : answer I = (count I : ℚ) := by
  rw [answer,ordered_solve _ (chosen_cover I),count_words]

theorem order_size {I : Input} {k : ℕ} (h : hasCoverAtMost I k) :
    (orders (chosen I)).card ≤ (2*k).factorial :=
  (orders_le _).trans (Nat.factorial_le (chosen_le h))

theorem core_length {I : Input} {k : ℕ} (h : hasCoverAtMost I k)
    (c : ↥(orders (chosen I))) : c.val.length ≤ 2*k := by
  rw [((mem_orders _ _).mp c.property).1.length_eq,Finset.length_toList]
  exact chosen_le h

theorem type_bound {I : Input} {k : ℕ} (h : hasCoverAtMost I k)
    (c : ↥(orders (chosen I))) : types c.val.length ≤ types (2*k) := by
  have b := core_length h c
  exact Nat.add_le_add b (Nat.mul_le_mul (Nat.succ_le_succ b) (Nat.succ_le_succ b))

theorem census_mass {V T : Type} [Fintype V] [Fintype T] [DecidableEq T] (f : V → T) :
    populationDegree (census f) = Fintype.card V := by
  simp only [populationDegree,census_apply]
  exact Fintype.card_sigma.symm.trans (Fintype.card_congr (Equiv.sigmaFiberEquiv f))

theorem input_dimensions {I : Input} {k : ℕ} (h : hasCoverAtMost I k)
    (c : ↥(orders (chosen I))) :
    Fintype.card (Slot c.val) ≤ 4*k+2 ∧
    types c.val.length ≤ types (2*k) ∧
    populationDegree (census (typeOf c.val)) = I.n := by
  have := core_length h c
  refine ⟨?_,type_bound h c, (census_mass _).trans (vertex_card I)⟩
  rw [Fintype.card_fin]
  unfold HasseFixedCoreCount.bound
  omega

end HasseCounting
