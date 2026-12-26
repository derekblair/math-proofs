import HasseFrameSolve
import HassePointEvaluation

/-! The executable grid uses explicit numberings, which need not agree
with the abstract serial numbers in the original sample bound. -/
namespace HasseCounting.Stack.Reader
open HasseVertexCoverFPT Points CoMoMGenericMinors CoMoMRecursiveEvaluator
open CoMoMRecursiveGeneric CoMoMParameterDegree CoMoMCoefficientGrowth

noncomputable def sample (I : Input) (i : ℕ) := (retained I).getD i 0

theorem sample_ready (I : Input) (j i : ℕ) (hi : i < (retained I).length)
    {k : ℕ} (hk : hasCoverAtMost I k) :
    Ready (types (2*k)) (4*k+2) I.n (types (order I j).length)
      (perturb (roundD I j) (roundB I j) (sample I i)) (fun _ => 1)
      (signed (census (Exec.kind (order I j)))) := by
  have hl : (order I j).length ≤ 2*k := by
    unfold order
    rw [pick_length, (Exec.core_perm I).length_eq, Finset.length_toList]
    exact chosen_le hk
  have hr : types (order I j).length ≤ types (2*k) :=
    Nat.add_le_add hl (Nat.mul_le_mul (Nat.succ_le_succ hl) (Nat.succ_le_succ hl))
  have hm : Fintype.card (Slot (order I j)) ≤ 4*k+2 := by
    rw [Fintype.card_fin]
    unfold HasseFixedCoreCount.bound
    omega
  have ht : (sample I i : ℚ) ∈ Exec.grid (roundD I j) (roundB I j)
      (Fintype.card (Vertex I)) := by
    rw [retained_grid]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  rw [Exec.grid_eq, vertex_card] at ht
  refine ⟨hr, (recursiveGoodSample_properties _ _ _ _ _ ht).2, ?_, by simp,
    by simpa using Nat.add_le_add hm hr, ?_⟩
  · intro q t
    have b : Small (roundB I j q t) ((4*k+2+1)^types (2*k)) := by
      have hq : q.val+1 ≤ 4*k+2 := q.isLt.trans_le (by simpa using hm)
      have he : Exec.exponent _ t + 1 ≤ types (2*k) := (Exec.number _ t).isLt.trans_le hr
      exact ⟨_, (Nat.pow_le_pow_left (Nat.le_succ_of_le hq) _).trans
        (Nat.pow_le_pow_right (by omega) he), rfl⟩
    have a : Small (roundD I j q t) 1 := by
      unfold roundD matrix GapWordCoefficients.row
      split
      · exact ⟨1, le_rfl, Nat.cast_one.symm⟩
      · exact ⟨0, by decide, Nat.cast_zero.symm⟩
    have v : Small (sample I i : ℚ) (gridSize (types (2*k)) (4*k+2) I.n) := by
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      refine ⟨x+1, ?_, by simp [← eq]⟩
      have z : x+1 ≤ gridSize (types (order I j).length) (Fintype.card (Slot (order I j))) I.n :=
        Finset.mem_range.mp hx
      refine z.trans ?_
      unfold gridSize degreeBound
      gcongr
    exact a.add (v.mul b)
  · intro t
    simp only [signed,Finsupp.mapRange_apply,Int.toNat_natCast]
    have h := (census_mass (Exec.kind (order I j))).trans (vertex_card I)
    exact (Finset.single_le_sum (f := fun l => census (Exec.kind (order I j)) l)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans h.le

noncomputable def value (I : Input) (j i : ℕ) :=
  Exec.point (types (order I j).length) (perturb (roundD I j) (roundB I j) (sample I i))
    (fun _ => 1) (roundP I j)

theorem sample_pair (I : Input) (j i : ℕ) (hi : i < (retained I).length)
    {k : ℕ} (hk : hasCoverAtMost I k) :
    ((value I j i).num : ℚ) / (1 : ℚ) = value I j i ∧
    |(value I j i).num| < (2 : ℤ)^bitBudget (types (2*k)) (4*k+2) I.n := by
  obtain ⟨y,hy,eq⟩ := FrameSolve.point_nat (sample_ready I j i hi hk)
  change value I j i = y at eq
  rw [eq]
  simp only [Rat.num_natCast, Int.cast_natCast, div_one, true_and,
    abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast hy

end HasseCounting.Stack.Reader
