import MathProofs.HasseJump.ExpressionSaturatePentagon

/-! # The five original vertices survive both tests -/

namespace HasseJump.Clique.Search.Saturated.Pentagon
open HasseTreedepth Param Finset
open Profiles (quotient project)

variable (n : ℕ)

private theorem cycle : ¬ ForestAfter (HasseAdj (tail n).code.rel) ∅ := by
  let a : Fin (tail n).code.N := ⟨0,by change _ < n+5; omega⟩
  let b : Fin (tail n).code.N := ⟨1,by change _ < n+5; omega⟩
  let c : Fin (tail n).code.N := ⟨2,by change _ < n+5; omega⟩
  let d : Fin (tail n).code.N := ⟨3,by change _ < n+5; omega⟩
  let e : Fin (tail n).code.N := ⟨4,by change _ < n+5; omega⟩
  let s : Finset (Fin (tail n).code.N) := {a,b,c,d,e}
  have ab : Covers (tail n).code.rel a b := by
    refine ⟨(rel n _ _).mpr (by change less 0 1; decide),fun z l r => ?_⟩
    have h : less 0 z.val := (rel n _ _).mp l
    have g : less z.val 1 := (rel n _ _).mp r
    unfold less at h g
    omega
  have ac : Covers (tail n).code.rel a c := by
    refine ⟨(rel n _ _).mpr (by change less 0 2; decide),fun z l r => ?_⟩
    have h : less 0 z.val := (rel n _ _).mp l
    have g : less z.val 2 := (rel n _ _).mp r
    unfold less at h g
    omega
  have be : Covers (tail n).code.rel b e := by
    refine ⟨(rel n _ _).mpr (by change less 1 4; decide),fun z l r => ?_⟩
    have h : less 1 z.val := (rel n _ _).mp l
    have g : less z.val 4 := (rel n _ _).mp r
    unfold less at h g
    omega
  have cd : Covers (tail n).code.rel c d := by
    refine ⟨(rel n _ _).mpr (by change less 2 3; decide),fun z l r => ?_⟩
    have h : less 2 z.val := (rel n _ _).mp l
    have g : less z.val 3 := (rel n _ _).mp r
    unfold less at h g
    omega
  have de : Covers (tail n).code.rel d e := by
    refine ⟨(rel n _ _).mpr (by change less 3 4; decide),fun z l r => ?_⟩
    have h : less 3 z.val := (rel n _ _).mp l
    have g : less z.val 4 := (rel n _ _).mp r
    unfold less at h g
    omega
  intro forest
  obtain ⟨x,hx,one⟩ := forest s ⟨a,by simp [s]⟩ (by simp)
  simp only [s,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have eq : (1 : ℕ) = 2 := congrArg Fin.val (one b (by simp [s]) c (by simp [s]) (.inl ab) (.inl ac))
    contradiction
  · have eq : (0 : ℕ) = 4 := congrArg Fin.val (one a (by simp [s]) e (by simp [s]) (.inr ab) (.inl be))
    contradiction
  · have eq : (0 : ℕ) = 3 := congrArg Fin.val (one a (by simp [s]) d (by simp [s]) (.inr ac) (.inl cd))
    contradiction
  · have eq : (2 : ℕ) = 4 := congrArg Fin.val (one c (by simp [s]) e (by simp [s]) (.inr cd) (.inl de))
    contradiction
  · have eq : (1 : ℕ) = 3 := congrArg Fin.val (one b (by simp [s]) d (by simp [s]) (.inr be) (.inr de))
    contradiction

theorem cyclic : Woods.eligible (tail n) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have f := (Woods.passes_iff (quotient (tail n))).mp h
  apply cycle n
  intro s hs _
  obtain ⟨x,m,one⟩ := f (s.image (project (tail n))) (hs.image _) (by simp)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp m
  refine ⟨u,hu,fun y hy z hz a b => distinct n ?_⟩
  exact one _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hz)
    ((Profiles.target_eq false (tail n) u y).mpr a) ((Profiles.target_eq false (tail n) u z).mpr b)

theorem large : Two.test 4 0 (tail n) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,hi,e⟩ := whole n
  have s := (Two.size_le (tail n) _).mp le_rfl i hi
  rw [e,size] at s
  have high := Two.ceiling_mono ((show 5 ≤ n+5 by omega).trans s)
  have low := high.trans ((Two.test_iff 4 0 (tail n)).mp h)
  rw [Two.reserve,pow_zero,mul_one] at low
  exact (show Two.ceiling 4 < Two.ceiling 5 by decide).not_ge low

theorem unresolved (d : Bool) : Woods.ready d (tail n) = false := by
  rw [Local.ready_eq,large,cyclic] <;> rfl

end HasseJump.Clique.Search.Saturated.Pentagon
