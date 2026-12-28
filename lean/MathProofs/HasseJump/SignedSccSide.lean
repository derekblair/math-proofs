import MathProofs.HasseJump.SignedSccWidth
import MathProofs.HasseJump.SignedSccPalette

/-! # A signed time bound in the original palette and the smaller local side

The cut is computed independently of both parameters. The equivalence
concerns the width used in this estimate, not the complexity of any
alternative signed algorithms.
-/

namespace HasseJump.Clique.Active.Scc
open HasseTreedepth Param CountProgram
open Targets (Source)
open Interval (Request bound)

theorem side_le (x : Source) : side x ≤ width x := Interval.side_le (cut x)

private theorem bound_mono {j k : ℕ} (le : j ≤ k) (b : ℕ) : bound j b ≤ bound k b := by
  have grow : Monotone Interval.profiles := fun _ _ h =>
    Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide : 0 < 4) h)
  have col : Interval.colors j ≤ Interval.colors k :=
    grow (Nat.mul_le_mul_right 8 (grow (Nat.mul_le_mul_left 4 le)))
  exact max_le_max (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ le))
    (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ col))

theorem side_bound (x : Source) {b : ℕ} (h : side x ≤ b) :
    width x ≤ bound (Search.coverWidth x.1) b := by
  have le : Search.coverWidth (cut x).1 ≤ Search.coverWidth x.1 := palette_le x false
  exact (Interval.side_bound (cut x) h).trans (bound_mono le b)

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

end HasseJump.Clique.Active.Scc
