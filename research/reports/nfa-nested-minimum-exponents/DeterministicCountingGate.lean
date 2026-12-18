import FiniteCountingProducts

namespace DeterministicCountingGate
open FiniteCountingProducts
open scoped BigOperators Matrix

variable {G A : Type*} [Fintype G] [DecidableEq G]

def matrix (next : A → G → G) (a : A) : Counts G :=
  fun i j => if j=next a i then 1 else 0

omit [Fintype G] in
theorem ordinary (next : A → G → G) (a : A) (i j : G) :
    matrix next a i j ≤ 1 := by
  unfold matrix
  split <;> omega

theorem path_count (next : A → G → G) (w : List A) (i j : G) :
    word (matrix next) w i j = if j=w.foldl (fun s a => next a s) i then 1 else 0 := by
  induction w generalizing i with
  | nil =>
    by_cases h : j=i
    · subst j
      simp
    · have h' : i≠j := Ne.symm h
      simp [h,h']
  | cons a w ih =>
    rw [word_cons,Matrix.mul_apply]
    rw [Finset.sum_eq_single (next a i)]
    · rw [matrix,ite_eq_left rfl,one_mul,ih,List.foldl_cons]
    · intro b _ hb
      simp [matrix,hb]
    · intro h
      exact (h (Finset.mem_univ _)).elim

theorem gate_count (next : A → G → G) (w : List A) (i : G) (F : Finset G) :
    total (word (matrix next) w) {i} F =
      if w.foldl (fun s a => next a s) i ∈ F then 1 else 0 := by
  unfold total
  simp only [Finset.sum_singleton,path_count]
  by_cases hf : w.foldl (fun s a => next a s) i ∈ F
  · rw [ite_eq_left hf,Finset.sum_eq_single (w.foldl (fun s a => next a s) i)]
    · simp
    · intro b _ hb
      simp [hb]
    · exact fun h => (h hf).elim
  · rw [ite_eq_right hf]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    have hne : b≠w.foldl (fun s a => next a s) i := fun h => hf (h ▸ hb)
    simp [hne]

#print axioms gate_count
end DeterministicCountingGate
