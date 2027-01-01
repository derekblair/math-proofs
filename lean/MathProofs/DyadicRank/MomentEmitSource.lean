import MathProofs.DyadicRank.MomentEmitPeak
import MathProofs.DyadicRank.FormulaOrder

/-! A source role (no incoming arcs) has a feasible right-hand
report for any chosen vertex. Other roles need not pass their tests.
Their products are still emitted in the unpruned formula. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Finset
open scoped Classical
open Tape.Formula (collect_peak_iff gather)
open MomentShore (colors slates tint eligibleAt tip)
variable {I V J : Type}

theorem member_peak {s : Finset V} {j : V} (hj : j ∈ s) (f : V → Tape.Formula J) :
    (f j).peak + 1 ≤ (gather s f).peak :=
  (collect_peak_iff f s.toList _).mp le_rfl j (mem_toList.mpr hj)

variable [DecidableEq I]
variable (N : V → List V) (E : I → I → Prop)

theorem tip_attained {i : I} (he : ∀ j, ¬E j i) {s : Finset V} {x : V} (hx : x ∈ s)
    {M : I → V → Prop} (hm : M i x) : 2 ≤ (tip N E s {i} M).peak := by
  have hu : x ∈ eligibleAt N E s M i :=
    mem_filter.mpr ⟨hx,hm,fun h => (he i h).elim⟩
  have hs : ({i} : Finset I) ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i,mem_singleton_self i⟩
  rw [tip,ite_eq_right hs,ite_eq_left (card_singleton i)]
  refine le_trans ?_ (member_peak (mem_singleton_self i) _)
  exact Nat.succ_le_succ (member_peak hu (fun y => Tape.Formula.leaf (i,y)))

variable [DecidableEq V] [Fintype I]

theorem source_slate {s t : Finset V} {B C : Finset I} {i : I} {x : V}
    (hx : x ∈ t) (hi : i ∈ C) :
    ∃ u ∈ slates N s t B C, tint N s B x = u i := by
  have hc : C ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i,hi⟩
  have hu : tint N s B x ∈ colors N s t B C := by
    by_cases hb : B = ∅
    · rw [tint,ite_eq_left hb]
      exact MomentShore.blank _ _ _ _ _
    rw [tint,ite_eq_right hb,colors,ite_eq_right (not_or.mpr ⟨hb,hc⟩)]
    exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hx))
  let a : I → ↥(colors N s t B C) := fun _ => ⟨_,hu⟩
  unfold slates
  refine ⟨_,mem_image_of_mem _ (mem_univ a),?_⟩
  exact (ite_eq_left (mem_union_right B hi)).symm

end DyadicRank.MomentEmit
