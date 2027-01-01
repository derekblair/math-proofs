import MathProofs.HasseJump.WeightedDebits

/-! # The nonnegative part of a signed selection problem

A winning required set contains no negative edge. The order is kept
intact when restricting the comparison to sets with this property.
-/

namespace HasseJump.Clique.Active
open Finset SignedDecisions

def Legal {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R]
    (w : V × V → ℤ) (S : V → V → Bool) : Prop :=
  Feasible (coversB R) S ∧ ∀ a b, S a b = true → 0 ≤ w (a,b)

def readback {V W : Type} (name : W → V) (S : V → V → Bool) :=
  fun i j => S (name i) (name j)

variable {V W : Type} [Fintype V] {R : V → V → Prop} [DecidableRel R]
  {w : V × V → ℤ} {v : W × W → ℤ} {name : W → V}

section Winners
variable [DecidableEq V] [IsStrictOrder V R] {S : Selection V}

theorem winner_legal (h : S ∈ winners w R) : Legal R w S := by
  have ok := ((mem_winners w R S).mp h).1
  have zero := ((Verifier.Weighted.Ties.winner_iff w ok).mp h).2
  refine ⟨ok,fun a b e => ?_⟩
  have le := single_le_sum (f := Verifier.Weighted.Ties.debit w)
    (fun _ _ => Nat.zero_le _) (mem_arcsOf.mpr e)
  rw [selectionWeight] at zero
  rw [zero,Verifier.Weighted.Ties.debit] at le
  omega

theorem mem_winner :
    S ∈ winners w R ↔ Legal R w S ∧ ∀ U, Legal R w U → score w U ≤ score w S := by
  constructor
  · intro h
    exact ⟨winner_legal h,fun U hu => ((mem_winners w R S).mp h).2 U hu.1⟩
  · rintro ⟨ok,best⟩
    obtain ⟨U,hu,eq,upper⟩ := clipped_optimum w R
    have win : U ∈ winners w R :=
      (mem_winners w R U).mpr ⟨hu,fun Y h => (upper Y h).trans_eq eq.symm⟩
    refine (mem_winners w R S).mpr ⟨ok.1,fun Y h => ?_⟩
    exact ((upper Y h).trans_eq eq.symm).trans (best U (winner_legal win))

end Winners

variable (support : ∀ S, Legal R w S → ∀ a b, S a b = true →
  (∃ i, name i = a) ∧ ∃ j, name j = b)

include support in
theorem readback_inj {S U : Selection V} (s : Legal R w S) (u : Legal R w U)
    (eq : readback name S = readback name U) : S = U := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := support S s a b h
    exact (congrFun (congrFun eq i) j).symm.trans h
  · intro h
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := support U u a b h
    exact (congrFun (congrFun eq i) j).trans h

include support in
theorem score_readback [Fintype W] (inj : Function.Injective name)
    (weight : ∀ S, Legal R w S → ∀ i j, S (name i) (name j) = true →
      v (i,j) = w (name i,name j))
    {S : Selection V} (h : Legal R w S) : score v (readback name S) = score w S := by
  unfold score
  refine sum_bij (fun p _ => (name p.1,name p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ e
    have hit := mem_arcsOf.mp e
    exact mem_arcsOf.mpr hit
  · intro a _ b _ e
    exact Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e))
  · rintro ⟨a,b⟩ e
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := support S h a b (mem_arcsOf.mp e)
    have hit := mem_arcsOf.mp e
    exact ⟨(i,j),mem_arcsOf.mpr hit,rfl⟩
  · rintro ⟨i,j⟩ e
    have hit := mem_arcsOf.mp e
    exact weight S h i j hit

end HasseJump.Clique.Active
