import MathProofs.HasseJump.WeightedOptimum
import MathProofs.HasseJump.Realization
import MathProofs.HasseJump.SignedDecisions

/-! # A vertex list by reading one refined optimum

The table needs no back pointers. The tie break also forces the returned
list to have exactly the decoded bumps, including zero weight pairs.
For signed weights the requested subset can be smaller than that set.
-/

namespace HasseJump.Clique.Verifier.Weighted
open Finset HasseTreedepth SignedDecisions

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype K]
  {xs : List V} {t : Term V K}

def recover (xs : List V) (w : V × V → ℕ) (t : Term V K) : Selection V :=
  let es := xs.product xs
  let m := value xs (refineWeights w es) t
  fun x y => readDecision es m (x,y)

variable [Fintype V] {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
  {D : V → V → Prop}

theorem recover_eq (w : V × V → ℕ) (all : ∀ x, x ∈ xs) (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) :
    Feasible (coversB lt) (recover xs w t) ∧
    ∀ T, Feasible (coversB lt) T → selectionWeight (refineWeights w (xs.product xs)) T ≤
      selectionWeight (refineWeights w (xs.product xs)) (recover xs w t) := by
  let es := xs.product xs
  let wt := refineWeights w es
  obtain ⟨u,_,hf,_,bound⟩ := weighted_optimum lt wt
  obtain ⟨lam,hl⟩ := hf.2.2.2
  have eq : value xs wt t = selectionWeight wt (selOf lt (posUnder u)) := by
    rw [value_eq wt all term reach]
    exact le_antisymm (maxSel_le wt fun R f h => bound R ⟨h.1,h.2.1,h.2.2.1,f,h.2.2.2⟩)
      (le_maxSel wt (lam := lam) ⟨hf.1,hf.2.1,hf.2.2.1,hl⟩)
  have out : recover xs w t = selOf lt (posUnder u) := by
    funext x y
    change readDecision es (value xs wt t) (x,y) = _
    rw [eq]
    exact readDecision_weight w es _ (x,y) (List.mem_product.mpr ⟨all x,all y⟩)
  rw [out]
  exact ⟨hf,bound⟩

def vertices (lt : V → V → Prop) [DecidableRel lt] (xs : List V) (w : V × V → ℕ)
    (t : Term V K) :=
  Refinement.realize xs (fun x y => decide (lt x y)) (coversB lt) (recover xs w t)

theorem vertices_eq (w : V × V → ℕ) (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) :
    let u := vertices lt xs w t
    u ∈ exts lt univ ∧ recover xs w t = selOf lt (posUnder u) ∧
      ∀ v ∈ exts lt univ, bumpWeight lt w v ≤ bumpWeight lt w u := by
  let u := vertices lt xs w t
  let es := xs.product xs
  let a := recover xs w t
  let b := selOf lt (posUnder u)
  let wt := refineWeights w es
  obtain ⟨ok,best⟩ := recover_eq w all term reach
  have spec : u ∈ exts lt univ ∧ ∀ x y, a x y = true → b x y = true :=
    Refinement.realize_correct xs nd all ok
  have eq : selectionWeight wt a = selectionWeight wt b := by
    refine le_antisymm ?_ (best b (feasible_iff_realized.mpr ⟨u,spec.1,fun _ _ h => h⟩))
    exact sum_le_sum_of_subset_of_nonneg
      (fun e he => mem_arcsOf.mpr (spec.2 e.1 e.2 (mem_arcsOf.mp he)))
      (fun _ _ _ => Nat.zero_le _)
  have same : a = b := by
    funext x y
    have m : (x,y) ∈ es := List.mem_product.mpr ⟨all x,all y⟩
    exact (readDecision_weight w es a (x,y) m).symm.trans
      ((congrArg (fun n => readDecision es n (x,y)) eq).trans (readDecision_weight w es b (x,y) m))
  refine ⟨spec.1,same,fun v hv => weight_priority w es _ _ ?_⟩
  exact (best (selOf lt (posUnder v)) (feasible_iff_realized.mpr ⟨v,hv,fun _ _ h => h⟩)).trans_eq eq

theorem signed_winner (w : V × V → ℤ) (all : ∀ x, x ∈ xs) (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) :
    trim w (recover xs (clip w) t) ∈ winners w lt := by
  obtain ⟨ok,best⟩ := recover_eq (clip w) all term reach
  obtain ⟨u,hu,adj⟩ := feasible_iff_realized.mp ok
  refine (mem_winners w lt _).mpr ⟨feasible_iff_realized.mpr ⟨u,hu,?_⟩,?_⟩
  · exact fun x y h => adj x y (Bool.and_eq_true_iff.mp h).1
  · intro T hT
    rw [score_trim]
    exact (score_le w T).trans (Int.ofNat_le.mpr (weight_priority (clip w) _ _ _ (best T hT)))

end HasseJump.Clique.Verifier.Weighted
