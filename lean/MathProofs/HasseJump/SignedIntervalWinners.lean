import MathProofs.HasseJump.SignedIntervalWeights
import MathProofs.HasseJump.SignedCompression

/-! # Thinning preserves the winning matrices, coordinate by coordinate

An unselected new cover cannot tie under old labels. Such a tie
would force both endpoints to be active, and then all intermediates
would still be present. For the reverse direction use strict gaps on
the intervals containing an inactive vertex.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram SignedDecisions
open Targets (Source)

variable (x : Source) (S : Selection (Fin x.1.code.N))

theorem to_mask (h : Legal x.1.code.rel (wt x) S) :
    Legal (thin x).code.rel (wt (mask x)) S := by
  have : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  have hit (a b) (e : S a b = true) := (coversB_eq_true _).mp (h.1.1 a b e)
  have both (a b) (e : S a b = true) := ends x a b (hit a b e) (h.2 a b e)
  obtain ⟨f,ok⟩ := h.1.2.2.2
  refine ⟨⟨?_,h.1.2.1,h.1.2.2.1,f,?_⟩,?_⟩
  · intro a b e
    obtain ⟨ha,hb⟩ := both a b e
    exact (coversB_eq_true _).mpr (cover x a b ha hb (hit a b e))
  · intro a b e
    have c := (coversB_eq_true _).mp e
    by_cases old : Covers x.1.code.rel a b
    · exact ok a b ((coversB_eq_true _).mpr old)
    have ab := sub x a b c.1
    have bound := along ok ab
    refine ⟨fun t => (old (hit a b t)).elim,fun _ => lt_of_le_of_ne bound.1 ?_⟩
    intro tie
    obtain ⟨⟨u,au⟩,⟨v,vb⟩⟩ := bound.2 tie
    refine old ⟨ab,?_⟩
    intro z az zb
    obtain ⟨l,r⟩ := between x a b (both a u au).1 (both v b vb).2 az zb
    exact c.2 z l r
  · intro a b e
    exact (h.2 a b e).trans_eq (agree x a b (hit a b e)).symm

theorem from_mask (h : Legal (thin x).code.rel (wt (mask x)) S) :
    Legal x.1.code.rel (wt x) S := by
  have hR : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  have hT : IsStrictOrder _ (thin x).code.rel := (thin x).isPoset
  have hit (a b) (e : S a b = true) := eligible x a b (h.2 a b e)
  obtain ⟨f,ok⟩ := h.1.2.2.2
  refine ⟨⟨fun a b e => (coversB_eq_true _).mpr (hit a b e).1,h.1.2.1,h.1.2.2.1,
    spacing (active x) f (fun a b e => (hit a b e).2.2) ?_ ?_⟩,
    fun a b e => (hit a b e).2.1⟩
  · intro a b ha hb old
    exact ok a b ((coversB_eq_true _).mpr (cover x a b ha hb old))
  · intro a b z ha hb idle az zb
    obtain ⟨u,v⟩ := between x a b ha hb az zb
    have l := along ok u
    have r := along ok v
    refine lt_of_le_of_ne (l.1.trans r.1) fun same => ?_
    obtain ⟨y,e⟩ := (r.2 (le_antisymm r.1 (same.ge.trans l.1))).1
    exact idle (hit z y e).2.2.1

theorem score_eq (h : Legal x.1.code.rel (wt x) S) : score (wt (mask x)) S = score (wt x) S := by
  unfold score
  refine Finset.sum_congr rfl ?_
  rintro ⟨a,b⟩ e
  exact agree x a b ((coversB_eq_true _).mp (h.1.1 a b (mem_arcsOf.mp e)))

theorem winners_eq : opt (mask x) = opt x := by
  have hR : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  have hT : IsStrictOrder _ (mask x).1.code.rel := (mask x).1.isPoset
  ext U
  refine (mem_winner (R := (mask x).1.code.rel) (w := wt (mask x)) (S := U)).trans
    (Iff.trans ?_ (mem_winner (R := x.1.code.rel) (w := wt x) (S := U)).symm)
  constructor
  · rintro ⟨ok,best⟩
    have old := from_mask x U ok
    refine ⟨old,fun Z good => ?_⟩
    have le := best Z (to_mask x Z good)
    exact (score_eq x Z good).symm.le.trans (le.trans_eq (score_eq x U old))
  · rintro ⟨ok,best⟩
    refine ⟨to_mask x U ok,fun Z good => ?_⟩
    have old := from_mask x Z good
    exact (score_eq x Z old).le.trans ((best Z old).trans_eq (score_eq x U ok).symm)

theorem optimum_eq : maxSel (clip (wt (mask x)))
    (coversB (X := Fin (thin x).code.N) (thin x).code.rel) =
    maxSel (clip (wt x)) (coversB x.1.code.rel) := by
  have hR : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  have hT : IsStrictOrder _ (thin x).code.rel := (thin x).isPoset
  exact (transfer_value (R := x.1.code.rel) (T := (thin x).code.rel)
    (w := wt x) (v := wt (mask x)) (name := id) (fun _ _ e => e) (to_mask x)
    (fun _ _ a b _ => ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩)
    (fun U h => ⟨U,from_mask x U h,rfl⟩)
    (fun _ h a b e => agree x a b ((coversB_eq_true _).mp (h.1.1 a b e)))).symm

end HasseJump.Clique.Active.Interval
