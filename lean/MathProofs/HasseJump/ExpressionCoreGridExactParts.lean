import MathProofs.HasseJump.ExpressionCoreGridExact

/-! # Exact discovery after restoring components and profile classes

On a mixed input the old search may already suffice on individual parts.
The radius test is needed only for the other profile quotients. When all
quotients meet the structural bounds, we get a polynomial time and output
bound with no parameter in the coefficient.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Slots.Syntax
open Profiles (width quotient)
open Exterior (Fast Tapes Orders fast_input)
open Parts (part)

variable (d : Bool) (e l j a : ℕ)

def Mixed (p : Poset) :=
  ∀ i < p.code.N, let q := part p i
    (screen d e natural (automatic l) q).1 = false →
    (screen d e natural (automatic l) (quotient q)).1 = false →
      Light d j a (quotient q) ∨
      (enhanced d e natural (automatic l) (quotient q)).1 ≤ width d p

theorem mixed_exact (M : CostModel) :
    Tapes M d (Mixed d e l j a) id ∧ Orders M d (Mixed d e l j a) id := by
  have gen := enhanced_time d e natural (automatic l) (natural_time d M)
    ((fast_input M d (fun _ => True)).post (pts_automatic l))
  have cost := restore_fast (widen_time d e l j a M)
    (restrict_fast gen (fun _ _ => trivial))
  have tapes : Tapes M d (Mixed d e l j a) id := by
    refine from_parts (restrict_fast cost ?_) ?_
    · rintro _ ⟨p,_,i,hi,rfl⟩
      exact ⟨p,trivial,i,hi,rfl⟩
    intro p good i hi
    apply restore_fits (widen_sound d e l j a) _ (Parts.width_part p i d)
    intro miss skip
    obtain ⟨old,_⟩ := widen_miss d e l j a miss
    obtain ⟨core,big⟩ := widen_miss d e l j a skip
    have fit := (good i hi old core).resolve_left
      (fun light => big.not_ge (light.few (connected p i)))
    exact ⟨_,fit,(enhanced_spec d e natural (automatic l) _).2.2⟩
  exact ⟨tapes,tapes.orders⟩

def AllLight (p : Poset) :=
  ∀ i < p.code.N, Light d j a (quotient (part p i))

theorem all_light_width {p : Poset} (h : AllLight d j a p) :
    width d p ≤ max 1 j := by
  rw [← Parts.palette_eq]
  apply (Parts.colours_le_iff d p _).mpr
  refine ⟨le_max_left _ _,fun i hi => ?_⟩
  rw [← Profiles.width_eq]
  exact (h i hi).1.trans (le_max_right _ _)

/-- Polynomial time and output size on the promise, from the numbered
order alone. Neither the quotient decompositions nor their bounds are
supplied as additional inputs. -/
theorem polynomial (M : CostModel) :
    ∃ (w : Poset → Source) (t : Poset → ℕ) (c b : ℕ), M.Runs w t ∧
      ∀ p, AllLight d j a p → t p + csize (w p) ≤ c * (p.code.N+1)^b ∧
        LocalSupports.PresentsAt d p (w p) (width d p) := by
  obtain ⟨w,⟨t,run,g,b,cost⟩,spec⟩ := (mixed_exact d 0 0 j a M).1
  refine ⟨w,t,Param.sup g (max 1 j),b,run,fun p h => ?_⟩
  have ok : Mixed d 0 0 j a p := fun i hi _ _ => .inl (h i hi)
  have le := Param.le_sup g (all_light_width d j a h)
  have hit : Fits d p (w p) (width d p) := spec p ok
  obtain ⟨lo,hi,pres⟩ := fits_bounds hit
  exact ⟨(cost p ok).trans (Nat.mul_le_mul_right _ le),lo.antisymm hi ▸ pres⟩

theorem all_light_of_degree {D : ℕ} {p : Poset}
    (h : ∀ i < p.code.N, let q := quotient (part p i)
      width d q ≤ j ∧ Degree q D) : AllLight d j (j*(D*(D+1))) p :=
  fun i hi => light_fixed (h i hi).1 (h i hi).2

end HasseJump.Clique.Search.Cores.Traces.Grid
