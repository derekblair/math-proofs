import DeterministicCountingGate

namespace SkeletonSupportGate
open Matrix FiniteCountingProducts DeterministicCountingGate
open scoped BigOperators

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

def reached (M : Counts Q) (I : Finset Q) : Finset Q :=
  Finset.univ.filter (fun j => ∃ i ∈ I, 0<M i j)

omit [DecidableEq Q] in
theorem mem_reached (M : Counts Q) (I : Finset Q) (j : Q) :
    j∈reached M I ↔ ∃ i∈I, 0<M i j := by simp [reached]

@[simp] theorem reached_one (I : Finset Q) : reached 1 I=I := by
  ext j
  rw [mem_reached]
  simp only [Matrix.one_apply]
  constructor
  · rintro ⟨i,hi,h⟩
    by_cases e : i=j
    · exact e ▸ hi
    · simp [e] at h
  · exact fun h => ⟨j,h,by simp⟩

omit [DecidableEq Q] in
theorem reached_mul (M N : Counts Q) (I : Finset Q) :
    reached (M*N) I = reached N (reached M I) := by
  ext j
  simp only [mem_reached,Matrix.mul_apply,Finset.sum_pos_iff,Finset.mem_univ,true_and,
    Nat.pos_iff_ne_zero,mul_ne_zero_iff]
  constructor
  · rintro ⟨i,hi,k,hM,hN⟩
    exact ⟨k,⟨i,hi,hM⟩,hN⟩
  · rintro ⟨k,⟨i,hi,hM⟩,hN⟩
    exact ⟨i,hi,k,hM,hN⟩

def next (M : A → Counts Q) (a : A) (I : Finset Q) := reached (M a) I

theorem final_state (M : A → Counts Q) (w : List A) (I : Finset Q) :
    w.foldl (fun s a => next M a s) I = reached (word M w) I := by
  induction w generalizing I with
  | nil => simp
  | cons a w ih =>
    rw [List.foldl_cons,ih,word_cons,reached_mul,next]

def finals (F : Finset Q) : Finset (Finset Q) :=
  Finset.univ.filter (fun S => ∃ f∈F, f∈S)

theorem is_final_iff (M : Counts Q) (I F : Finset Q) :
    reached M I ∈ finals F ↔ 0<total M I F := by
  simp only [finals,Finset.mem_filter,Finset.mem_univ,true_and,mem_reached,
    total,Finset.sum_pos_iff]
  constructor
  · rintro ⟨f,hf,i,hi,h⟩
    exact ⟨i,hi,f,hf,h⟩
  · rintro ⟨i,hi,f,hf,h⟩
    exact ⟨f,hf,i,hi,h⟩

theorem exact_gate (M : A → Counts Q) (I F : Finset Q) (w : List A) :
    total (word (matrix (next M)) w) {I} (finals F) =
      if 0<total (word M w) I F then 1 else 0 := by
  rw [gate_count,final_state]
  simp only [is_final_iff]

#print axioms exact_gate
end SkeletonSupportGate
