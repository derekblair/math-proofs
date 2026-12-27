import MathProofs.HasseJump.BagOutputCost

/-! # Size of the returned decomposition, independently of the tables -/

namespace HasseJump.Frontier
open HasseTreedepth Param Finset

namespace BagTree

theorem record_at {V : Type} (f : V → ℕ) {T : BagTree V} {e : Bool × List ℕ}
    (h : e ∈ write f T) : ∃ p, e.2 = (T.look p).map f := by
  induction T with
  | tip b =>
    rw [write,List.mem_singleton] at h
    subst e
    exact ⟨[],rfl⟩
  | fork b l r il ir =>
    rcases (mem_fork f).mp h with (hl|hr) | rfl
    · obtain ⟨p,hp⟩ := il hl
      exact ⟨false :: p,hp⟩
    · obtain ⟨p,hp⟩ := ir hr
      exact ⟨true :: p,hp⟩
    · exact ⟨[],rfl⟩

variable {n k : ℕ} {G : Fin n → Fin n → Prop} {T : BagTree (Fin n)}

theorem Valid.row_bound (h : Valid G T k) (p : Path) : (T.look p).length ≤ n := by
  rw [← List.toFinset_card_of_nodup (h.full.distinct p)]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem Valid.tape_bound (h : Valid G T k) (len : (write Fin.val T).length ≤ 2*n+1) :
    csize (write Fin.val T) ≤ (2*n+1)*(n*n+n+4) + (2*n+1) + 1 := by
  have size : ∀ e ∈ write Fin.val T, csize e ≤ n*n+n+4 := by
    rintro ⟨a,b⟩ he
    obtain ⟨p,eq⟩ := record_at Fin.val he
    change b = (T.look p).map Fin.val at eq
    subst b
    have bd : ∀ i ∈ (T.look p).map Fin.val, i < n := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      exact x.isLt
    have out := csize_le_of_entries bd
    rw [List.length_map] at out
    rw [csize_prod]
    have := h.row_bound p
    have := Nat.mul_le_mul_right n (h.row_bound p)
    have := csize_bool_le a
    omega
  rw [csize_list]
  exact Nat.add_le_add_right (Nat.add_le_add ((sum_map_le_of_mem size).trans
    (Nat.mul_le_mul_right _ len)) len) 1

end BagTree

namespace Transfer.Traversal

theorem decompose_size (P : Poset) :
    let n := P.code.N
    csize (decompose P) ≤ (2*n+1)*(n*n+n+4) + 4*n + 6 := by
  let n := P.code.N
  let a := decompose P
  let T := (Sheets.selected P).bags
  have valid : BagTree.Valid (HasseAdj P.code.rel) T a.2.1 := decompose_valid P
  have tape : a.2.2 = BagTree.write Fin.val T := by
    unfold a
    rw [decompose_eq] <;> rfl
  have measured : a.2.1 = BagTree.width a.2.2 := rfl
  have peak : a.2.1 ≤ n := by
    rw [measured,tape,BagTree.width_le]
    exact fun p => (valid.row_bound p).trans (Nat.le_succ _)
  have len : a.2.2.length ≤ 2*n+1 := (decompose_bounds P).2.2.2
  rw [tape] at len
  have cost : csize a.2.2 ≤ (2*n+1)*(n*n+n+4) + (2*n+1) + 1 := by
    rw [tape]
    exact valid.tape_bound len
  have lo : a.1 ≤ a.2.1 := (decompose_bounds P).1.trans (decompose_bounds P).2.1
  change csize (a.1,a.2.1,a.2.2) ≤ (2*n+1)*(n*n+n+4) + 4*n + 6
  calc
    csize (a.1,a.2.1,a.2.2) = (a.1+1) + ((a.2.1+1) + csize a.2.2 + 1) + 1 := rfl
    _ ≤ (n+1) + ((n+1) + ((2*n+1)*(n*n+n+4) + (2*n+1) + 1) + 1) + 1 :=
      Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ (lo.trans peak))
        (Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ peak) cost)))
    _ = _ := by ring

/-- The specification of the code uses no internal schedule. -/
theorem decompose_spec (P : Poset) :
    let a := decompose P
    let w := treewidth (HasseAdj P.code.rel)
    a.1 ≤ w ∧ w ≤ a.2.1 ∧ a.2.1 ≤ 5*(a.1+1) ∧ a.2.2.length ≤ 2*P.code.N+1 ∧
      ∃ T : BagTree (Fin P.code.N), BagTree.Valid (HasseAdj P.code.rel) T a.2.1 ∧
        a.2.2 = BagTree.write Fin.val T ∧ BagTree.read a.2.2 = some (BagTree.number Fin.val T) := by
  dsimp only
  obtain ⟨lo,hi,bound,len⟩ := decompose_bounds P
  refine ⟨lo,hi,bound,len,_,decompose_valid P,?_,decompose_read P⟩
  rw [decompose_eq] <;> rfl

end Transfer.Traversal
end HasseJump.Frontier
