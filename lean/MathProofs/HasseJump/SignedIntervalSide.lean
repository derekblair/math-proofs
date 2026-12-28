import MathProofs.HasseJump.SignedIntervalFPT
import MathProofs.HasseJump.SignedIntervalBags
import MathProofs.HasseJump.CliqueBagSide

/-! # A criterion for bounding the smaller width by the original palette

The excluded balanced rectangle may be on either Hasse graph. Its side
and the palette are parameters of the bound only. Neither is supplied to
the machine. The equivalence characterizes this width argument, without
claiming a lower bound on the time of signed optimization.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Targets (Source)

noncomputable def side (x : Source) :=
  min (Biclique.side (HasseAdj x.1.code.rel)) (Biclique.side (HasseAdj (thin x).code.rel))

def bound (k b : ℕ) := max (3 * (k * max 1 b)) (3 * (colors k * max 1 b))

theorem side_le (x : Source) : side x ≤ width x :=
  le_min ((min_le_left _ _).trans (Biclique.side_spec _).2)
    ((min_le_right _ _).trans (Biclique.side_spec _).2)

theorem side_bound (x : Source) {b : ℕ} (h : side x ≤ b) :
    width x ≤ bound (Search.coverWidth x.1) b := by
  unfold side at h
  rcases min_le_iff.mp h with a | a
  · have small := (Biclique.thin_iff _ _).mpr a
    have le := ((Biclique.sandwich x.1).2.trans (Nat.sub_le _ _)).trans
      (Nat.mul_le_mul_left 3 (Biclique.parameter_le x.1 small))
    exact (min_le_left _ _).trans (le.trans (le_max_left _ _))
  have le := width_thin x (le_max_left 1 b)
    ((Biclique.thin_iff _ _).mpr (a.trans (le_max_right _ _)))
  exact (min_le_right _ _).trans ((le.trans (Nat.sub_le _ _)).trans (le_max_right _ _))

theorem bounded_iff (A : Source → Prop) :
    (∃ f : ℕ → ℕ, ∀ x, A x → width x ≤ f (Search.coverWidth x.1)) ↔
      ∃ h : ℕ → ℕ, ∀ x, A x → side x ≤ h (Search.coverWidth x.1) := by
  constructor
  · rintro ⟨f,le⟩
    exact ⟨f,fun x a => (side_le x).trans (le x a)⟩
  · rintro ⟨h,le⟩
    exact ⟨fun k => bound k (h k),fun x a => side_bound x (le x a)⟩

theorem side_time (M : CostModel) :
    ∃ (t : Request → ℕ) (e : ℕ), M.Runs deliver t ∧
      ∀ h : ℕ → ℕ, ∃ f : ℕ → ℕ, ∀ u : Request,
        side u.1 ≤ h (Search.coverWidth u.1.1) →
        t u + csize (deliver u) ≤ f (Search.coverWidth u.1.1) * (Biclique.measure u + 1)^e := by
  obtain ⟨t,run,g,e,le⟩ := deliver_fpt M
  refine ⟨t,e,run,fun h => ⟨fun k => Param.sup g (bound k (h k)),fun u small => ?_⟩⟩
  exact (le u).trans (Nat.mul_le_mul_right _ (Param.le_sup g (side_bound u.1 small)))

noncomputable def bySide : Parameterized where
  I := Request
  size := Biclique.measure
  param := fun u => Search.coverWidth u.1.1 + side u.1

theorem side_fpt (M : CostModel) :
    ∃ t, M.Runs deliver t ∧ FPTBound bySide (fun u => t u + csize (deliver u)) := by
  obtain ⟨t,run,g,e,le⟩ := deliver_fpt M
  refine ⟨t,run,fun s => Param.sup (fun k => Param.sup g (bound k s)) s,e,fun u => ?_⟩
  let k := Search.coverWidth u.1.1
  let s := k + side u.1
  have a : width u.1 ≤ bound k s := side_bound u.1 (Nat.le_add_left _ _)
  have b : k ≤ s := Nat.le_add_right _ _
  exact (le u).trans (Nat.mul_le_mul_right _ ((Param.le_sup g a).trans
    (Param.le_sup (fun j => Param.sup g (bound j s)) b)))

end HasseJump.Clique.Active.Interval
