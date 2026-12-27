import MathProofs.DyadicRank.BitmapFill

/-! A fixed array of page numbers. The live suffix starts at top.
The list is a proof witness only. A pop skips one cell and a push
overwrites the preceding cell, without moving the suffix. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
variable {m : ℕ} {i : Fin m} {xs : List (Fin m)}

structure FreeStack (m : ℕ) where
  cells : Array (Fin m)
  top : ℕ

def initialStack (m : ℕ) : FreeStack m := ⟨Array.ofFn id,0⟩
def FreeStack.peek (s : FreeStack m) := s.cells[s.top]?
def FreeStack.pop (s : FreeStack m) : FreeStack m := ⟨s.cells,s.top+1⟩
def FreeStack.push (s : FreeStack m) (i : Fin m) : FreeStack m :=
  ⟨s.cells.setIfInBounds (s.top-1) i,s.top-1⟩

structure Suffix (s : FreeStack m) (xs : List (Fin m)) : Prop where
  size : s.cells.size = m
  endAt : s.top + xs.length = m
  read : ∀ j < xs.length, s.cells[s.top+j]? = xs[j]?

variable {s : FreeStack m}

theorem initialStack_spec (m : ℕ) : Suffix (initialStack m) (List.finRange m) := by
  refine ⟨by simp [initialStack],by simp [initialStack],?_⟩
  intro j hj
  have h : j < m := by simpa using hj
  simp only [initialStack,zero_add,Array.getElem?_ofFn,dite_eq_left h,id_eq,
    List.getElem?_eq_getElem hj,List.getElem_finRange]

theorem Suffix.empty (h : Suffix s []) : s.peek = none := by
  have he : s.top = m := by simpa using h.endAt
  exact Array.getElem?_eq_none (h.size.trans he.symm).le

theorem Suffix.take (h : Suffix s (i :: xs)) : s.peek = some i ∧ Suffix s.pop xs := by
  have he := h.endAt
  rw [List.length_cons] at he
  refine ⟨by simpa [FreeStack.peek] using h.read 0 (by simp),h.size,?_,?_⟩
  · change s.top+1+xs.length = m
    omega
  · intro j hj
    change s.cells[s.top+1+j]? = _
    rw [show s.top+1+j = s.top+(j+1) by omega]
    exact (h.read (j+1) (by simpa using hj)).trans (List.getElem?_cons_succ ..)

theorem Suffix.put (h : Suffix s xs) (hp : 0 < s.top) (i : Fin m) :
    Suffix (s.push i) (i :: xs) := by
  have he := h.endAt
  have hi : s.top-1 < s.cells.size := by rw [h.size]; omega
  refine ⟨by simp [FreeStack.push,h.size],?_,?_⟩
  · simp only [FreeStack.push,List.length_cons]
    omega
  · intro j hj
    cases j with
    | zero => simp [FreeStack.push,Array.getElem?_setIfInBounds,hi]
    | succ j =>
      have hj' : j < xs.length := by simpa using hj
      simp only [FreeStack.push,Array.getElem?_setIfInBounds,if_pos hi,
        List.getElem?_cons_succ,show s.top-1+(j+1) = s.top+j by omega]
      split_ifs <;> first | exact h.read j hj' | omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
