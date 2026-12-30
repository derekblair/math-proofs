import MathProofs.HasseJump.ExpressionSaturatePeak
import MathProofs.HasseJump.ExpressionChainWriter

/-! # Forest certificates pass to every component

Map a local representative into the global quotient. Equality of global
profiles restricts to equality on the component, so this map is injective
even when two different components share an isolated profile.
-/

namespace HasseJump.Clique.Search.Saturated.Local
open HasseTreedepth Param Finset
open Profiles (quotient embed project)
open Parts (part name chain)

variable (p : Poset) (i : ℕ)

def includeClass (x : Fin (quotient (part p i)).code.N) :=
  project p (name p i (embed (part p i) x))

theorem include_injective : Function.Injective (includeClass p i) := by
  intro x y h
  have e : project (part p i) (embed (part p i) x) =
      project (part p i) (embed (part p i) y) := by
    refine (Profiles.same_class _ _ _).mpr fun z => ?_
    exact (Profiles.same_class p (name p i (embed (part p i) x))
      (name p i (embed (part p i) y))).mp h (name p i z)
  rwa [Profiles.project_embed,Profiles.project_embed] at e

theorem include_edge (x y : Fin (quotient (part p i)).code.N) :
    HasseAdj (quotient (part p i)).code.rel x y ↔
      HasseAdj (quotient p).code.rel (includeClass p i x) (includeClass p i y) := by
  let a := embed (part p i) x
  let b := embed (part p i) y
  have e := Profiles.target_eq false (part p i) a b
  dsimp only [a,b] at e
  rw [Profiles.project_embed,Profiles.project_embed] at e
  exact e.trans ((Parts.target_iff p i false a b).trans
    (Profiles.target_eq false p (name p i a) (name p i b)).symm)

theorem eligible_part (h : Woods.eligible p = true) : Woods.eligible (part p i) = true := by
  have f := (Woods.passes_iff (quotient p)).mp h
  apply (Woods.passes_iff (quotient (part p i))).mpr
  intro s hs _
  obtain ⟨u,hu,one⟩ := f (s.image (includeClass p i)) (hs.image _) (by simp)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  refine ⟨x,hx,fun y hy z hz a b => include_injective p i ?_⟩
  exact one _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hz)
    ((include_edge p i x y).mp a) ((include_edge p i x z).mp b)

variable (d : Bool)

theorem no_requests (h : Woods.eligible p = true) : residual d p = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply maxList_le
  intro v hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  rw [request,Woods.ready_of_forest d _ (eligible_part p j h),Bool.cond_true]
  exact le_rfl

theorem eligible_peak (h : Woods.eligible p = true) : peak d p ≤ 1 := by
  have le := residual_bound d p
  rwa [no_requests p d h,pow_zero] at le

theorem chain_forest (n : ℕ) : ForestAfter (HasseAdj (chain n).code.rel) ∅ := by
  intro s hs _
  let x := s.min' hs
  refine ⟨x,s.min'_mem hs,fun y hy z hz a b => Fin.ext ?_⟩
  have l : x.val ≤ y.val := s.min'_le _ hy
  have r : x.val ≤ z.val := s.min'_le _ hz
  have ay : x.val + 1 = y.val ∨ y.val + 1 = x.val :=
    (or_congr (Parts.chain_edge (n := n) x y) (Parts.chain_edge (n := n) y x)).mp a
  have az : x.val + 1 = z.val ∨ z.val + 1 = x.val :=
    (or_congr (Parts.chain_edge (n := n) x z) (Parts.chain_edge (n := n) z x)).mp b
  omega

theorem chain_peak (n : ℕ) : peak d (chain n) ≤ 1 :=
  eligible_peak _ d (Woods.forest_eligible _ (chain_forest n))

theorem on_eligible (M : CostModel) :
    ∃ t, M.Runs (assemble d) t ∧ ∃ C e : ℕ, ∀ q, Woods.eligible q = true →
      t q + csize (assemble d q) ≤ C * (q.code.N + 2)^e := by
  obtain ⟨⟨t,run,a⟩,b⟩ := time d M
  obtain ⟨C,e,le⟩ := a.add b
  refine ⟨t,run,C,e,fun q h => (le q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  have := eligible_peak q d h
  unfold budget
  omega

end HasseJump.Clique.Search.Saturated.Local
