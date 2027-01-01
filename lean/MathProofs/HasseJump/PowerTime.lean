import MathProofs.HasseJump.Universe
import MathProofs.HasseJump.SlotSyntaxBounds

/-! # Charging a fixed base raised to the first input coordinate -/

namespace HasseJump
open HasseTreedepth Param Clique.Slots.Syntax

theorem power_within {M : CostModel} {A : Type} [Code A] (m : ℕ) :
    Within M (charge (A := A) (fun k => m^k)) (fun q : ℕ × A => m^q.1) := by
  have init : PTS M fun q : ℕ × A => (m,q.1) := (PTS.const m).pair PTS.fst
  have start : Within M (charge (A := A) (fun k => m^k)) (fun q : ℕ × A => (m,q.1)) :=
    Within.of_pts init (fun _ => Nat.le_add_right _ _)
  obtain ⟨t,run,bound⟩ := start.1
  obtain ⟨u,g,poly,calcPow,cost⟩ := runs_powF (M := M)
  have base : PolyIn (charge (A := A) (fun k => m^k)) (charge (A := A) (fun k => m^k)) := PolyIn.self
  have size : PolyIn (fun q : ℕ × A => m^q.1 + m + q.1) (charge (A := A) (fun k => m^k)) := by
    refine (base.add (PolyIn.const m)).mono ?_
    intro q
    have h := csize_fst_le q
    rw [csize_nat] at h
    have first : q.1 ≤ csize q := (Nat.le_succ _).trans h
    calc
      m^q.1 + m + q.1 = q.1 + m^q.1 + m := by ac_rfl
      _ ≤ csize q + m^q.1 + m :=
        Nat.add_le_add_right (Nat.add_le_add_right first _) _
  have exp : PolyIn (fun q : ℕ × A => u (m,q.1)) (charge (A := A) (fun k => m^k)) := by
    have p : PolyIn (fun q : ℕ × A => u (m,q.1)) (fun q => m^q.1 + m + q.1) :=
      PolyIn.of_poly poly (fun q => cost (m,q.1))
    exact PolyIn.comp (f := id) p size
  refine ⟨⟨_,M.of_eq (M.comp run calcPow) (fun q => (powF_eq m q.1).symm),bound.add exp⟩,?_⟩
  refine (base.add (PolyIn.const 1)).mono fun q => ?_
  exact Nat.succ_le_succ (Nat.le_add_left (m^q.1) (csize q))

end HasseJump
