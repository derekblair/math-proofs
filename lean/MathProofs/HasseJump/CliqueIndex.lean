import MathProofs.HasseJump.CliqueAnnotation
import MathProofs.HasseJump.SignedDecisions

/-! # Signed counts and indexing in expression order

This is a reference implementation by cancellation over Boolean matrices.
Its keys are the leaf and union questions. It assumes no uniqueness of an
extension or a rank witness realizing a given selection.
-/

namespace HasseJump.Clique
open HasseTreedepth Finset PrefixRank SignedDecisions
open scoped Classical

variable {V K : Type} [Fintype V] [DecidableEq V]
  (w : V × V → ℤ) (lt : V → V → Prop) [DecidableRel lt]

noncomputable def annotationCount (p : Decisions (Test V)) : ℕ :=
  (∑ T ∈ univ.filter (fun T : Selection V =>
      score w T = (maxSel (clip w) (coversB lt) : ℤ) ∧ accepts id p T),
    contribution (coversB lt) T).toNat

theorem annotationCount_eq (p : Decisions (Test V)) :
    annotationCount w lt p = (fiber id (winners w lt) p).card := by
  rw [annotationCount,signed_count,Int.toNat_natCast]
  apply congrArg Finset.card
  ext T
  simp only [mem_fiber,winners,mem_filter,mem_univ,true_and]
  tauto

theorem annotation_inverse [DecidableEq K] [IsStrictOrder V lt]
    {D : V → V → Prop} {t : Term V K} (term : t.Presents true D)
    (lo : ∀ x y, Covers lt x y → D x y) (hi : ∀ x y, D x y → lt x y)
    (ks : List K) (all : ∀ a, a ∈ ks) :
    let c := annotationCount w lt
    let qs := questions ks t
    (∀ T ∈ winners w lt, PrefixRank.rank id c T qs [] < c [] ∧
      unrank c qs [] (PrefixRank.rank id c T qs []) = qs.map (fun q => q T)) ∧
    ∀ i, i < c [] → ∃ T ∈ winners w lt, PrefixRank.rank id c T qs [] = i ∧
      unrank c qs [] i = qs.map (fun q => q T) := by
  have sep := questions_separate all lo hi term (winners w lt)
    (fun T h => ((mem_winners w lt T).mp h).1)
  exact PrefixRank.inverse id (winners w lt) (annotationCount w lt)
    (annotationCount_eq w lt) (questions ks t) (by simpa only [List.map_id] using sep)

end HasseJump.Clique
