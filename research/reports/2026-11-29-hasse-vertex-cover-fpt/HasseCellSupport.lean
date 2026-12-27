import HasseDotFrame

/-! At a positive sample every slot accepts each letter with positive
weight. The convolution equation then makes every feasible replicated
coefficient strictly positive. A successor division can classify the
zero quotients using just the offset and the inactive target. -/
namespace HasseCounting.Stack.SampleSweep
open CoMoMRecursiveEvaluator CoMoMActualStep CoMoMSquareSystem
  CoMoMCoefficientGrowth VertexCoverMoments
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem SampleData.positive {M r h t w : ℕ} {D : Fin M → Alphabet r → ℚ} {s : Store Reg}
    (data : SampleData h t w D s) (ht : 0 < t) : ∀ k j, 0 < D k j := by
  have pos (q p : ℕ) : 0 < sampleEntry h t q p := by
    have a : 0 ≤ Grid.acceptZ h q p := by
      unfold Grid.acceptZ
      split_ifs <;> norm_num
    have b : 0 < Grid.powerZ q p := by unfold Grid.powerZ; positivity
    exact add_pos_of_nonneg_of_pos a (mul_pos b (by exact_mod_cast ht))
  intro k j
  rw [data.columns]
  exact_mod_cast pos k.val (Exec.number r j).val

/-- In the distinguished replica one can consume any letter with a
positive remaining population. All other contributions are nonnegative. -/
private theorem replica_positive {J K : Type} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {D : K → J → ℚ} {B : ℕ}
    (entries : Entries D B) (hd : ∀ k j, 0 < D k j) (m : K → ℕ) (k : K) (N : J →₀ ℕ) :
    0 < G D (VertexCoverMoments.bump m k) N := by
  have nonneg (b : K → ℕ) (P : J →₀ ℕ) : 0 ≤ G D b P := by
    obtain ⟨x,_,eq⟩ := coefficients_small entries _ b P le_rfl
    rw [eq]
    positivity
  suffices ∀ q : ℕ, ∀ P : J →₀ ℕ, populationDegree P = q →
      0 < G D (VertexCoverMoments.bump m k) P from
    this _ N rfl
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro P hq
    by_cases empty : P = 0
    · rw [empty,gZero]
      exact zero_lt_one
    have exists_pos : ∃ j, 0 < P j := by
      by_contra no
      apply empty
      exact Finsupp.ext fun j => Nat.eq_zero_of_le_zero (not_lt.mp fun hj => no ⟨j,hj⟩)
    obtain ⟨j,hj⟩ := exists_pos
    have le := (GapWordCoefficients.admissible_iff P j).mpr hj
    have smaller := predecessorDegree P j le
    rw [ceCoeff]
    refine add_pos_of_nonneg_of_pos (nonneg m P) (Finset.sum_pos' ?_ ?_)
    · intro a _
      refine mul_nonneg (hd k a).le ?_
      unfold prev
      split
      · exact nonneg _ _
      · exact le_rfl
    · refine ⟨j,Finset.mem_univ _,mul_pos (hd k j) ?_⟩
      rw [prev,ite_eq_left le]
      exact ih (populationDegree (P - Finsupp.single j 1)) (by omega) _ rfl

/-- Every stored level, including level zero, has the same support in
each slot. This also covers frames with a negative inactive target. -/
theorem levelCell_support {M r R B n : ℕ} {D : Fin M → Alphabet (r+1) → ℚ}
    {m : Fin M → ℕ} {p : Alphabet (r+1) →₀ ℤ}
    (h : Ready R B n (r+1) D m p) (hd : ∀ k j, 0 < D k j)
    (l : ℕ) (hl : l ≤ n) (i : Unknown (Alphabet r) (Fin M)) :
    levelCell D m (subTarget (⇑p)) l i.2.val i.1 ≠ 0 ↔
      ∀ j, (i.2.val j : ℤ) ≤ p (.inl j) := by
  have g := h.generic
  rw [Admissible] at g
  let N := subTarget (⇑p)
  have actual : cells D m p l = repArray (I := Alphabet r) D m N l := by
    rw [← FrameSolve.run_cells h]
    let oracle := CoMoMRecursiveEvaluator.evaluate r (inactiveD D)
    have run := Exec.run_eq (J := Alphabet r) D m N (Exec.point r (inactiveD D))
      oracle (Exec.point_eq r _ g.2) h.positive g.1 l
    exact run.trans (activeRunWith_exact (I := Alphabet r) D m N oracle
      (evaluate_exact r _ g.2) h.positive g.1 l)
  let Q : Alphabet (r+1) →₀ ℤ := target N l i.2.val
  have offset (j : Alphabet r) : Q (.inl j) = p (.inl j) - (i.2.val j : ℤ) :=
    target_inactive N l i.2.val j
  have eq : signedG D (VertexCoverMoments.bump m i.1) Q =
      (levelCell D m (subTarget (⇑p)) l i.2.val i.1 : ℚ) :=
    (congrFun actual i).symm.trans (levelCell_cast h l hl i)
  constructor
  · intro nz j
    by_contra bad
    have neg : Q (.inl j) < 0 := by
      rw [offset]
      omega
    apply nz
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero]
    exact eq.symm.trans (signedG_negative D (VertexCoverMoments.bump m i.1) Q neg)
  · intro fits zero
    have feasible : ∀ j, 0 ≤ Q j := by
      intro j
      change Coord (Alphabet r) at j
      cases j with
      | inl j =>
        rw [offset]
        exact sub_nonneg.mpr (fits j)
      | inr u =>
        cases u
        rw [show Q (.inr ()) = (l : ℤ) from target_active N l i.2.val ()]
        exact Int.natCast_nonneg l
    rw [zero,Int.cast_zero] at eq
    have pos := replica_positive h.entries hd m i.1 (natPop Q)
    exact (ne_of_gt pos) ((signedG_at_nonneg D _ Q feasible).symm.trans eq)

end HasseCounting.Stack.SampleSweep
