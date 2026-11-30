import FiniteCountingProducts
import DeterministicCountingGate
import DisjointCountingBranches
import SkeletonSupportGate
import PositiveBlockWords
import TwoMarkedRuns

namespace OrdinaryDilation
open Matrix FiniteCountingProducts DisjointCountingBranches PositiveBlockWords
open scoped BigOperators

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

abbrev States (Q : Type*) :=
  (Q × Phase) ⊕ ((Fin 4 × Finset Q) × Phase)

def liftStep (M : A → Counts Q) : Option A → Counts Q
  | none => 1
  | some a => M a

theorem lifted_word (M : A → Counts Q) (w : List (Option A)) :
    word (liftStep M) w = word M (w.filterMap id) := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [liftStep,ih]

def markStep (a : Option A) : Counts (Fin 4) :=
  if a.isNone then TwoMarkedRuns.pad else TwoMarkedRuns.delimiter

theorem mark_word (w : List (Option A)) :
    word markStep w = TwoMarkedRuns.transitions (w.map Option.isNone) := by
  unfold word TwoMarkedRuns.transitions
  rw [List.map_map]
  rfl

def shapeStep (a : Option A) : Counts Phase := DeterministicCountingGate.matrix next a

def scoreStep (M : A → Counts Q) (a : Option A) : Counts (States Q) :=
  branches (product (liftStep M a) (shapeStep a))
    (product (product (markStep a)
      (DeterministicCountingGate.matrix (SkeletonSupportGate.next (liftStep M)) a)) (shapeStep a))

def inputs (I : Finset Q) : Finset (States Q) :=
  sets (I.product {.cut}) ((({0} : Finset (Fin 4)).product {I}).product {.cut})

def outputs (F : Finset Q) : Finset (States Q) :=
  sets (F.product {.cut}) ((({3} : Finset (Fin 4)).product (SkeletonSupportGate.finals F)).product {.cut})

def score (M : A → Counts Q) (I F : Finset Q) (w : List (Option A)) : ℕ :=
  total (word (scoreStep M) w) (inputs I) (outputs F)

theorem exact_score (M : A → Counts Q) (I F : Finset Q) (w : List (Option A)) :
    score M I F w =
      if endPhase w .cut = .cut then
        if 0<total (word M (w.filterMap id)) I F then
          total (word M (w.filterMap id)) I F + word markStep w 0 3
        else 0
      else 0 := by
  unfold score scoreStep inputs outputs
  rw [word_branches,total_branches]
  simp only [product_word,total_product]
  have hshape : total (word shapeStep w) {Phase.cut} {Phase.cut} =
      if endPhase w .cut = .cut then 1 else 0 := by
    unfold shapeStep
    rw [DeterministicCountingGate.gate_count]
    by_cases h : w.foldl (fun s a => next a s) Phase.cut = Phase.cut <;> simp [endPhase,h]
  rw [hshape,SkeletonSupportGate.exact_gate,lifted_word]
  unfold total at *
  simp only [Finset.sum_singleton]
  split
  · simp only [mul_one]
    split
    · simp only [mul_one]
    · rename_i hpos
      simp only [mul_zero,add_zero]
      exact Nat.eq_zero_of_not_pos hpos
  · simp only [mul_zero,add_zero]

theorem score_on_blocks (M : A → Counts Q) (I F : Finset Q) (bs : List (ℕ×A)) :
    score M I F (inflate bs) =
      if 0<total (word M (bs.map Prod.snd)) I F then
        total (word M (bs.map Prod.snd)) I F + (bs.map (fun b => (b.1+1)^2)).sum
      else 0 := by
  have hphase := (gate_iff (inflate bs)).1.mpr ⟨bs,rfl⟩
  rw [exact_score,ite_eq_left hphase,decoded_inflate,mark_word,pad_profile]
  have h := (TwoMarkedRuns.all_blocks (bs.map (fun b => b.1+1))).1
  unfold TwoMarkedRuns.allBlocks TwoMarkedRuns.padded at h
  simp only [List.map_map,Function.comp_def] at h
  change TwoMarkedRuns.transitions _ 0 3 = (bs.map (fun b => (b.1+1)^2)).sum at h
  rw [h]

theorem length_blocks (bs : List (ℕ×A)) :
    (inflate bs).length = bs.length + (bs.map (fun b => b.1+1)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨k,a⟩ := b
    simp [inflate,ih]
    omega

theorem ordinary (M : A → Counts Q) (hM : ∀ a i j, M a i j≤1) :
    ∀ a i j, scoreStep M a i j≤1 := by
  intro a
  have hbase : ∀ i j, liftStep M a i j≤1 := by
    cases a with
    | none =>
      intro i j
      simp [liftStep,Matrix.one_apply]
      split <;> omega
    | some a => exact hM a
  have hm : ∀ i j, markStep a i j≤1 := by
    intro i j
    cases a <;> fin_cases i <;> fin_cases j <;>
      simp [markStep,TwoMarkedRuns.pad,TwoMarkedRuns.delimiter]
  exact ordinary_branches
    (ordinary_product hbase (DeterministicCountingGate.ordinary next a))
    (ordinary_product (ordinary_product hm
      (DeterministicCountingGate.ordinary (SkeletonSupportGate.next (liftStep M)) a))
      (DeterministicCountingGate.ordinary next a))

#print axioms exact_score
#print axioms score_on_blocks
#print axioms ordinary
end OrdinaryDilation
