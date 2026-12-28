import MathProofs.HasseJump.BagBlocksSplit

/-! # Combining components without enlarging the certificate

The left child has one fewer interior vertex than the component has
vertices. A single fork links it to the remaining suffix.
-/

namespace HasseJump.Frontier.Exact.Blocks
open HasseTreedepth Param Finset BagTree

variable (P : Poset) {k : ℕ}

theorem partition (i : ℕ) :
    group P i ∪ suffix P (i+1) = suffix P i ∧ Disjoint (group P i) (suffix P (i+1)) := by
  constructor
  · ext x
    rw [mem_union,mem_group,mem_suffix,mem_suffix]
    omega
  · apply disjoint_left.mpr
    intro x h m
    rw [mem_group] at h
    rw [mem_suffix] at m
    omega

private theorem fork {i : ℕ} {A C : Finset (Fin P.code.N)}
    {l u : BagTree (Fin P.code.N)}
    (hl : Witness P k A C l) (eq : A ∪ C = group P i)
    (size : (group P i).card = A.card + 1) (hu : Witness P k (suffix P (i+1)) ∅ u) :
    Witness P k (suffix P i) ∅ (.fork (row ∅) l u) := by
  obtain ⟨cover,dis⟩ := partition P i
  refine ⟨?_,rfl,?_,?_⟩
  · rw [union_empty]
    refine CoversRegion.fork (X := ∅) (L := group P i) (R := suffix P (i+1))
      (row_nd _) (row_set _) (by simp) cover ?_ ?_ ?_ (by simp) ?_ (by simp)
    · intro x hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      exact (disjoint_left.mp dis a b).elim
    · intro x hx y _ e
      rw [← cover,mem_union,mem_group,mem_suffix] at hx
      simp only [mem_group,mem_suffix,← label_edge P e]
      exact hx.elim (fun h => .inl ⟨h,h⟩) (fun h => .inr ⟨h,h⟩)
    · rw [← eq]
      exact hl.full
    · simpa only [union_empty] using hu.full
  · rintro (_ | ⟨a,p⟩)
    · change (row (∅ : Finset (Fin P.code.N))).length ≤ k+1
      rw [row_length,card_empty]
      exact Nat.zero_le _
    cases a
    · exact hl.small p
    · exact hu.small p
  · rw [write,List.length_append,List.length_append,List.length_singleton,
      hl.length,hu.length,← cover,card_union_of_disjoint dis]
    omega

theorem suffix_present (h : TreewidthLE (HasseAdj P.code.rel) k)
    (t i j : ℕ) (left : i+t = P.code.N) (room : (suffix P i).card < j) :
    ∃ T, write Fin.val T ∈ table P k j ∧ Witness P k (suffix P i) ∅ T := by
  induction t generalizing i j with
  | zero =>
    have empty : suffix P i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [mem_suffix] at hx
      have := label_lt P x
      omega
    cases j with
    | zero => omega
    | succ j =>
      refine keep (P := P) (k := k) (j := j) (T := .tip (row ∅))
        (suffix_key P (i := i) (by omega)) ⟨?_,rfl,?_,?_⟩ (pool_tip _ _)
      · rw [empty,empty_union]
        exact CoversRegion.tip (row_nd _) (row_set _)
      · rintro (_ | ⟨a,p⟩)
        · change (row (∅ : Finset (Fin P.code.N))).length ≤ k+1
          rw [row_length,card_empty]
          exact Nat.zero_le _
        · exact Nat.zero_le _
      · simp [write,empty]
  | succ t ih =>
    obtain ⟨cover,dis⟩ := partition P i
    rcases (group P i).eq_empty_or_nonempty with e | ne
    · rw [e,empty_union] at cover
      rw [← cover] at room ⊢
      exact ih (i+1) j (by omega) room
    cases j with
    | zero => omega
    | succ j =>
      rw [← cover,card_union_of_disjoint dis] at room
      obtain ⟨A,C,l,ml,hl,eq,size⟩ := entrance P (j := j) (by omega) ne h (by omega)
      obtain ⟨u,mu,hu⟩ := ih (i+1) j (by omega) (by omega)
      exact keep (suffix_key P (by omega)) (fork P hl eq size hu)
        (pool_fork _ ml mu (by rw [hl.length]; omega) (by rw [hu.length]; omega))

end HasseJump.Frontier.Exact.Blocks
