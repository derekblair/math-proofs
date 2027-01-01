import MathProofs.DyadicRank.Assembly

/-! The old half keeps its raw lists, including repetitions.
Only the chosen vertex of the extra half meets the old half. -/
noncomputable section
namespace DyadicRank.StoredPad
open Route (Input)
variable {n : ℕ}

def sides (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
def old (x : Fin n) := sides n (.inl x)
def extra (x : Fin n) := sides n (.inr x)

theorem old_injective : Function.Injective (@old n) :=
  fun _ _ h => Sum.inl.inj ((sides n).injective h)

theorem extra_injective : Function.Injective (@extra n) :=
  fun _ _ h => Sum.inr.inj ((sides n).injective h)

theorem old_ne_extra (x y : Fin n) : old x ≠ extra y := by
  intro h
  have he : (Sum.inl x : Fin n ⊕ Fin n) = .inr y := (sides n).injective h
  cases he

theorem cases_vertex (v : Fin (n+n)) : (∃ x : Fin n, v = old x) ∨ (∃ x : Fin n, v = extra x) := by
  obtain ⟨x,rfl⟩ := (sides n).surjective v
  cases x with
  | inl x => exact Or.inl ⟨x,rfl⟩
  | inr x => exact Or.inr ⟨x,rfl⟩

theorem sum_sides {K : Type} [AddCommMonoid K] (f : Fin (n+n) → K) :
    ∑ v, f v = (∑ x : Fin n, f (old x)) + ∑ x : Fin n, f (extra x) :=
  ((sides n).sum_comp f).symm.trans (Fintype.sum_sum_type (fun x => f (sides n x)))

def hostList (N : Input n) (a : Fin n) : Input (n+n) := fun v =>
  Sum.elim (fun x => extra a :: (N x).map old)
    (fun x => if x = a then (List.finRange n).map old else []) ((sides n).symm v)

theorem old_row (N : Input n) (a x : Fin n) :
    hostList N a (old x) = extra a :: (N x).map old := by
  simp only [hostList,old,Equiv.symm_apply_apply,Sum.elim_inl]

theorem extra_row (N : Input n) (a x : Fin n) :
    hostList N a (extra x) = if x = a then (List.finRange n).map old else [] := by
  simp only [hostList,extra,Equiv.symm_apply_apply,Sum.elim_inr]

theorem old_old (N : Input n) (a x y : Fin n) : old y ∈ hostList N a (old x) ↔ y ∈ N x := by
  rw [old_row,List.mem_cons,or_iff_right (old_ne_extra y a)]
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := List.mem_map.mp h
    exact old_injective he ▸ hz
  · exact fun h => List.mem_map.mpr ⟨y,h,rfl⟩

theorem old_extra (N : Input n) (a x y : Fin n) : extra y ∈ hostList N a (old x) ↔ y = a := by
  rw [old_row,List.mem_cons,extra_injective.eq_iff]
  exact or_iff_left (fun h => by
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    exact old_ne_extra i y hi)

theorem extra_old (N : Input n) (a x y : Fin n) : old y ∈ hostList N a (extra x) ↔ x = a := by
  rw [extra_row]
  split
  next h => exact iff_of_true (List.mem_map.mpr ⟨y,by simp,rfl⟩) h
  next h => exact iff_of_false (List.not_mem_nil) h

theorem extra_extra (N : Input n) (a x y : Fin n) : extra y ∉ hostList N a (extra x) := by
  rw [extra_row]
  split
  · intro h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    exact old_ne_extra i y hi
  · exact List.not_mem_nil

theorem loopless {N : Input n} (a : Fin n) (hn : ∀ x, x ∉ N x) :
    ∀ x, x ∉ hostList N a x := by
  intro v
  rcases cases_vertex v with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact fun h => hn x ((old_old N a x x).mp h)
  · exact extra_extra N a x x

end DyadicRank.StoredPad
