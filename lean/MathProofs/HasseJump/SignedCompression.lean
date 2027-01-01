import MathProofs.HasseJump.SignedReturn
import MathProofs.HasseJump.SignedKernelOrder
import MathProofs.HasseJump.CliqueSignedRead

/-! # A quadratic vertex bound for exact signed optimum counting

Active endpoints are defined by nonnegative weights, including zero.
Neither deleted vertices nor newly created covers can furnish a bump
of a winning required subset.
-/

namespace HasseJump.Clique.Active
open HasseTreedepth Param CountProgram SignedDecisions
open Targets (Source)

variable (x : Source)

theorem supported (S : Selection (Fin x.1.code.N)) (h : Legal x.1.code.rel (wt x) S)
    (a b) (e : S a b = true) :
    (∃ i, name x i = a) ∧ ∃ j, name x j = b := by
  have hit := ends x a b ((coversB_eq_true _).mp (h.1.1 a b e)) (h.2 a b e)
  exact ⟨included x a hit.1,included x b hit.2⟩

theorem paid (S : Selection (Fin x.1.code.N)) (h : Legal x.1.code.rel (wt x) S)
    (i j) (e : S (name x i) (name x j) = true) :
    wt (reduce x) (i,j) = wt x (name x i,name x j) :=
  weights x i j ((coversB_eq_true _).mp (h.1.1 _ _ e))

theorem down (S : Selection (Fin x.1.code.N)) (h : Legal x.1.code.rel (wt x) S) :
    Legal (reduce x).1.code.rel (wt (reduce x)) (readback (name x) S) := by
  have : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  exact descend (inj x) (rel x) (weights x) h (fun a b e => (supported x S h a b e).1)

theorem up (U : Selection (Fin (reduce x).1.code.N))
    (h : Legal (reduce x).1.code.rel (wt (reduce x)) U) :
    ∃ S, Legal x.1.code.rel (wt x) S ∧ readback (name x) S = U := by
  have oldOrder : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  have newOrder : IsStrictOrder _ (reduce x).1.code.rel := (reduce x).1.isPoset
  refine ascend (active x) (inj x) (rel x) (included x) (witness x) h ?_
  intro i j hit
  have le := h.2 i j hit
  have orig : Covers x.1.code.rel (name x i) (name x j) := by
    by_contra bad
    exact (negative x i j bad).not_ge le
  rw [weights x i j orig] at le
  exact ⟨orig,le,ends x _ _ orig le⟩

noncomputable def opt (x : Source) := Biclique.family x.1 x.2

theorem bijection : Set.BijOn (readback (name x)) (↑(opt x)) (↑(opt (reduce x))) := by
  have oldOrder : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  have newOrder : IsStrictOrder _ (reduce x).1.code.rel := (reduce x).1.isPoset
  exact transfer_bij (inj x) (down x) (supported x) (up x) (paid x)

theorem count_eq : (opt x).card = (opt (reduce x)).card := by
  have oldOrder : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  have newOrder : IsStrictOrder _ (reduce x).1.code.rel := (reduce x).1.isPoset
  exact transfer (inj x) (down x) (supported x) (up x) (paid x)

theorem optimum_eq : maxSel (clip (wt x)) (coversB x.1.code.rel) =
    maxSel (clip (wt (reduce x))) (coversB (reduce x).1.code.rel) := by
  have oldOrder : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  have newOrder : IsStrictOrder _ (reduce x).1.code.rel := (reduce x).1.isPoset
  exact transfer_value (inj x) (down x) (supported x) (up x) (paid x)

end HasseJump.Clique.Active
