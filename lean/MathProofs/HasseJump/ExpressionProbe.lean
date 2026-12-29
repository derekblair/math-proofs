import MathProofs.HasseJump.ExpressionCutPlan
import Mathlib.Data.Finset.Powerset

/-! # Exterior tests carried down a recursive partition

Tests are actual vertices on the other side of a cut. Agreement on
these vertices must imply agreement on the entire exterior. There is
no requirement that the tests be minimal or linearly independent.
-/

namespace HasseJump.Clique.Search.Probe
open Finset Cuts

variable {V : Type}

def Tests (G : V → V → Prop) (S T : Finset V) : Prop :=
  Disjoint S T ∧ ∀ x ∈ S, ∀ y ∈ S,
    (∀ z ∈ T, (G x z ↔ G y z) ∧ (G z x ↔ G z y)) →
    ∀ z ∉ S, (G x z ↔ G y z) ∧ (G z x ↔ G z y)

variable {G : V → V → Prop} {S T A U : Finset V}

theorem start [Fintype V] (G : V → V → Prop) : Tests G univ ∅ :=
  ⟨by simp,fun _ _ _ _ _ z hz => (hz (mem_univ z)).elim⟩

theorem one (G : V → V → Prop) (x : V) : Tests G {x} ∅ := by
  refine ⟨by simp,fun y hy z hz _ _ _ => ?_⟩
  rw [mem_singleton.mp hy,mem_singleton.mp hz]
  exact ⟨Iff.rfl,Iff.rfl⟩

variable [DecidableEq V]

theorem Tests.peel (h : Tests G S T) (v : V) :
    Tests G (S \ {v}) (insert v T) := by
  refine ⟨disjoint_left.mpr ?_,?_⟩
  · intro x hx hx'
    obtain ⟨xs,ne⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp hx' with e | xt
    · exact ne (mem_singleton.mpr e)
    · exact disjoint_left.mp h.1 xs xt
  intro x hx y hy eq z hz
  by_cases e : z = v
  · exact eq z (mem_insert.mpr (.inl e))
  exact h.2 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
    (fun w hw => eq w (mem_insert_of_mem hw)) z
    (fun zs => hz (mem_sdiff.mpr ⟨zs,fun m => e (mem_singleton.mp m)⟩))

/-- Only the old tests on the chosen side need to be carried forward. -/
theorem Tests.restrict (h : Tests G S T) (a : Tests G A U) :
    Tests G (S ∩ A) ((T ∩ A) ∪ U) := by
  refine ⟨disjoint_left.mpr ?_,?_⟩
  · intro x hx hx'
    obtain ⟨xs,xa⟩ := mem_inter.mp hx
    rcases mem_union.mp hx' with xt | xu
    · exact disjoint_left.mp h.1 xs (mem_inter.mp xt).1
    · exact disjoint_left.mp a.1 xa xu
  intro x hx y hy eq z hz
  obtain ⟨xs,xa⟩ := mem_inter.mp hx
  obtain ⟨ys,ya⟩ := mem_inter.mp hy
  have outside := a.2 x xa y ya (fun w hw => eq w (mem_union.mpr (.inr hw)))
  by_cases za : z ∈ A
  · refine h.2 x xs y ys ?_ z (fun zs => hz (mem_inter.mpr ⟨zs,za⟩))
    intro w wt
    by_cases wa : w ∈ A
    · exact eq w (mem_union.mpr (.inl (mem_inter.mpr ⟨wt,wa⟩)))
    · exact outside w wa
  · exact outside z za

variable [Fintype V] [DecidableRel G]

/-- On symmetric targets one bit per test suffices. -/
theorem Tests.binary (h : Tests G S T) (sym : ∀ x y, G x y → G y x) :
    load G S ≤ 2 ^ T.card := by
  classical
  let key (x : V) := T.filter (G x)
  let pick (r : Finset V) :=
    if e : ∃ x ∈ S, key x = r then row G S e.choose else (∅,∅)
  rw [← card_powerset]
  apply card_le_card_of_surjOn pick
  intro r hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  refine ⟨key x,mem_powerset.mpr (filter_subset _ _),?_⟩
  have e : ∃ y ∈ S, key y = key x := ⟨x,hx,rfl⟩
  dsimp only [pick]
  rw [dif_pos e]
  apply (same G).mpr
  refine h.2 _ e.choose_spec.1 _ hx ?_
  intro z hz
  have eq := congrArg (fun w : Finset V => z ∈ w) e.choose_spec.2
  have a : G e.choose z ↔ G x z := by simpa [key,hz] using Iff.of_eq eq
  exact ⟨a,⟨fun b => sym _ _ (a.mp (sym _ _ b)),fun b => sym _ _ (a.mpr (sym _ _ b))⟩⟩

end HasseJump.Clique.Search.Probe
