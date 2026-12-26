import PositiveTraceRun
import ObservedSeamPositions

open scoped BigOperators
namespace TraceActualPositions
open PositiveTraceRun ObservedSeamPositions GlobalGapWords LiteralWordRuns LiteralPathTransport
variable {Q A : Type*}

theorem pieces_count (D : ℕ) (l : List A) (b g : Fin D → List A) :
    (pieces D l b g).length = 2*D+1 := by
  induction D generalizing l with
  | zero => rfl
  | succ d ih => simp only [pieces,List.length_cons,ih]; omega

theorem reads_at {D : ℕ} (l : List A) (b g : Fin D → List A) (tr : Fin D → Q×Q)
    (q : Q) (p : Fin ((pieces D l b g).flatten.length+1)→Q)
    (he : observedSeams (pieces D l b g) p = seams D tr q) (i : Fin D) :
    p (seamPos (pieces D l b g) (2*i.val))=(tr i).1 ∧
    p (seamPos (pieces D l b g) (2*i.val+1))=(tr i).2 := by
  have congr_get {X Y : List Q} (he : X=Y) (m : ℕ) (hX : m < X.length) (hY : m < Y.length) :
      X[m] = Y[m] := by subst Y; rfl
  constructor
  · have h : 2*i.val < (pieces D l b g).length := by rw [pieces_count]; omega
    have hw := observed_at (pieces D l b g) p ⟨2*i.val,h⟩
    exact hw.symm.trans ((congr_get he _ _ _).trans (seams_first D tr q i))
  · have h : 2*i.val+1 < (pieces D l b g).length := by rw [pieces_count]; omega
    have hw := observed_at (pieces D l b g) p ⟨2*i.val+1,h⟩
    exact hw.symm.trans ((congr_get he _ _ _).trans (seams_second D tr q i))

variable [Fintype Q] [DecidableEq Q]

/-- Exact physical positions of both boundary states in every traced variable
block are realized by one literal accepting run. -/
theorem positive_summand_positions (δ : A → Matrix Q Q ℕ) (hBool : ∀ a s t, δ a s t ≤ 1)
    (I F : Finset Q) (D : ℕ) (l : List A) (b g : Fin (D+1) → List A)
    (tr : TraceMatrix.Trace Q (D+1))
    (hweight : 0 < TraceMatrix.fixedWeight (D+1) (initialVec δ I l)
      (fun i => word δ (g i)) (finalVec F) tr *
      ∏ i, word δ (b i) (tr i).1 (tr i).2) :
    ∃ s∈I, ∃ q∈F, ∃ p : ValidStates δ (pieces (D+1) l b g).flatten s q,
      ∀ i : Fin (D+1),
        p.val (seamPos (pieces (D+1) l b g) (2*i.val))=(tr i).1 ∧
        p.val (seamPos (pieces (D+1) l b g) (2*i.val+1))=(tr i).2 := by
  obtain ⟨s,hs,q,hq,p,hp⟩ := positive_summand δ hBool I F D l b g tr hweight
  exact ⟨s,hs,q,hq,p,reads_at l b g tr q p.val hp⟩

#print axioms positive_summand_positions
end TraceActualPositions
