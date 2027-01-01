import MathProofs.HasseJump.ExpressionPendantSite

/-! # Lifting a local repair to a full presentation -/

namespace HasseJump.Clique.Search.Pendant.Strip
open Term Finset Exterior

variable {V K : Type} [DecidableEq V] [DecidableEq K] {s : Strip V}
  {t : Term V K} {f : Future K}

def Repair (s : Strip V) (K : Type) [DecidableEq K] :=
  ∀ {t : Term V K} {f i z}, s.Site f t i z → ∃ u, s.Grown f t u

theorem grow (asym : s.d = true → ∀ x y, s.G x y → ¬ s.G y x)
    (build : s.Repair K) (h : s.Ready f t) : ∃ u, s.Grown f t u := by
  induction t generalizing f with
  | empty => exact (notMem_empty _ (h.all 0)).elim
  | leaf x a =>
    have eq : s.v 0 = s.v 1 := (mem_singleton.mp (h.all 0)).trans (mem_singleton.mp (h.all 1)).symm
    have e := (s.path 0 1).mpr (by decide)
    rw [eq] at e
    have bad := (s.path 1 1).mp e
    exact absurd bad (by decide)
  | paint a b t ih =>
    obtain ⟨u,g⟩ := ih (f := pull a b f) ⟨fits_paint.mp h.fits,h.all,h.bare,h.quiet⟩
    refine ⟨paint a b u,fits_paint.mpr g.fits,g.guide,g.mem,?_⟩
    intro x m
    obtain ⟨z,p,q,r⟩ := g.colors x m
    exact ⟨z,p,congrArg (recode a b) q,r⟩
  | link a b t ih =>
    have below : ∃ u, s.Grown (add s.d a b f) t u := by
      rcases locate h asym with m | ⟨i,z,site⟩
      · exact ih m
      · exact build site
    obtain ⟨u,g⟩ := below
    exact ⟨link a b u,fits_link.mpr ⟨g.fits,h.fits.valid.2⟩,g.guide,g.mem,g.colors⟩
  | fork l r il ir =>
    rcases mem_union.mp (h.all 0) with m|m
    · obtain ⟨u,g⟩ := il (h.left m)
      exact ⟨_,Grown.forkLeft h (h.left m) g⟩
    · obtain ⟨u,g⟩ := ir (h.flip.left m)
      exact ⟨_,(Grown.forkLeft h.flip (h.flip.left m) g).back h.fits.valid⟩

/-- Restrict first. No assumption on the previous supports or their order. -/
theorem normalize (asym : s.d = true → ∀ x y, s.G x y → ¬ s.G y x)
    (build : s.Repair K) (pres : t.Presents s.d s.G) :
    ∃ u : Term V K, u.Presents s.d s.G ∧ Guided s.D u := by
  let zero : Future K := fun _ => false
  have ok : Fits s.d s.G zero t := ⟨pres.1,fun x _ y _ => by simp [zero,pres.2.2]⟩
  have h : s.Ready zero (without s.E t) :=
    ⟨kept_fits _ ok,fun i => (kept _ _ _).mpr ⟨pres.2.1 _,s.base i⟩,
      fun _ m => ((kept _ _ _).mp m).2,by simp [zero]⟩
  obtain ⟨u,g⟩ := grow asym build h
  have full (x) : x ∈ u.verts := by
    rw [g.mem,kept,and_iff_right (pres.2.1 x)]
    exact (Classical.em (x ∈ s.E)).symm
  refine ⟨u,⟨g.fits.valid,full,fun x y => ?_⟩,g.guide⟩
  simpa [zero] using (g.fits.arcs x (full x) y (full y)).symm

end HasseJump.Clique.Search.Pendant.Strip
