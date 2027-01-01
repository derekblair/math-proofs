import MathProofs.HasseJump.AnnotationSparseHistogram

/-! # Optimization, ranking and recovery with the finite counter -/

namespace HasseJump.Clique.Verifier.Sparse
open Binary (Word value)
open HasseTreedepth Param Finset

variable {V K : Type} [DecidableEq K] [Fintype K] [Fintype V]

def best (ks : List K) (t : Term V K) :=
  let h := histogram ks t []
  ((range (Fintype.card V + 1)).filter fun j => 0 < column h j).sup id

def reply (ks : List K) (t : Term V K) (j : ℕ) (p : Word) : Word :=
  (digits (2 * Fintype.card V + 1) 2 (count ks t p j)).map fun a => decide (a = 1)

def walk (ks : List K) (t : Term V K) (j : ℕ) :=
  BinaryIndex.run (reply ks t j) (table ks t).width

variable {ks : List K} {t : Term V K}

theorem walk_spec (all : ∀ i, i ∈ ks) (t : Term V K) (j : ℕ) :
    walk ks t j = Counter.walk ks t j := by
  have eq : reply ks t j = Counter.reply ks t j := by
    funext p
    rw [reply,Counter.reply,count_spec all]
  rw [walk,Counter.walk,eq,(table_matches all t).width]

variable [DecidableEq V] {D : V → V → Prop} {lt : V → V → Prop}
  [DecidableRel lt] [IsStrictOrder V lt]

theorem best_eq (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) : best ks t = maxBumps (R := lt) univ := by
  rw [← Counter.best_eq term reach all]
  simp only [best,Counter.best,column_eq,count_spec all]

theorem inverse (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) (j : ℕ) :
    let rank := fun S => (walk ks t j false (answers ks t S)).2
    let seek := fun i => (walk ks t j true i).1
    (∀ S ∈ Counter.family ks t lt [] j, value (rank S) < count ks t [] j ∧
      seek (rank S) = answers ks t S) ∧
    ∀ i, value i < count ks t [] j → ∃ S ∈ Counter.family ks t lt [] j,
      value (rank S) = value i ∧ seek i = answers ks t S := by
  simp only [walk_spec all,count_spec all]
  exact Counter.inverse term reach all j

end HasseJump.Clique.Verifier.Sparse
