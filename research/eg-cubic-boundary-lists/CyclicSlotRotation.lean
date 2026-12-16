namespace EGCellCounts
variable {V I : Type*}
def cyclicStep {n : Nat} (i : Fin n) : Fin n :=
  if h : i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩
def cyclicBack {n : Nat} (i : Fin n) : Fin n :=
  if i.val=0 then ⟨n-1,by have := i.isLt; omega⟩ else ⟨i.val-1,by have := i.isLt; omega⟩

theorem cyclicStep_mod {n : Nat} (i : Fin n) : (cyclicStep i).val=(i.val+1)%n := by
  unfold cyclicStep
  split
  · rw [Nat.mod_eq_of_lt (by assumption)]
  · have hn : i.val+1=n := by omega
    simp [hn]

def cyclicRotate (n : Nat) : Equiv.Perm (Fin n) where
  toFun := cyclicStep
  invFun := cyclicBack
  left_inv := by
    intro i
    apply Fin.ext
    unfold cyclicStep cyclicBack
    split <;> rename_i h
    · have hh : i.val+1 ≠ 0 := by omega
      simp [hh]
    · have hh : n-1=i.val := by omega
      simpa using hh
  right_inv := by
    intro i
    apply Fin.ext
    unfold cyclicStep cyclicBack
    split <;> rename_i h
    · have hh : ¬ n-1+1<n := by omega
      simp [hh,h]
    · have hh : i.val-1+1<n := by omega
      simp only [dif_pos hh]
      omega

def step (r : I → List V) : Equiv.Perm (Slot r) :=
  Equiv.sigmaCongrRight (fun i => cyclicRotate (r i).length)

def vertex (r : I → List V) (s : Slot r) : V := (r s.1).get s.2

theorem slotPair_vertices (r : I → List V) (s : Slot r) :
    slotPair r s = (vertex r s, vertex r (step r s)) := by
  obtain ⟨i,k⟩ := s
  unfold slotPair pairs
  rw [List.getElem_zip]
  unfold vertex
  let l := r i
  have kl : k.val < l.length := k.isLt
  have len : (l.drop 1 ++ l.take 1).length = l.length := by
    simp only [List.length_append,List.length_drop,List.length_take]
    omega
  have kll : k.val < (l.drop 1 ++ l.take 1).length := by rwa [len]
  change (l[k.val], (l.drop 1 ++ l.take 1)[k.val]'kll) =
    (l[k.val],l.get (cyclicStep k))
  have he : l.drop 1 ++ l.take 1 = l.rotate 1 :=
    (List.rotate_eq_drop_append_take (by omega : 1 ≤ l.length)).symm
  have hs : (l.rotate 1)[k.val]'(by simp; exact k.isLt) = l.get (cyclicStep k) := by
    rw [List.getElem_rotate]
    exact congrArg l.get (Fin.ext (cyclicStep_mod k).symm)
  exact Prod.ext rfl ((List.getElem_of_eq he kll).trans hs)

#print axioms cyclicRotate
#print axioms slotPair_vertices
end EGCellCounts
