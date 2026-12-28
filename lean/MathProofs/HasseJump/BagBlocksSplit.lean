import MathProofs.HasseJump.BagBlocksLocal

/-! # A component needs exactly one fork at its entrance

A witness for the whole graph restricts to each connected component.
In the first split the right region is closed and has strictly fewer
vertices, so it must be empty.
-/

namespace HasseJump.Frontier.Exact.Blocks
open HasseTreedepth Param Finset BagTree

variable (P : Poset)

/-- Cutting the forest is only used for completeness, never by the machine. -/
theorem separate [DecidableRel (HasseAdj P.code.rel)] {k : ℕ} (i : ℕ)
    (h : TreewidthLE (HasseAdj P.code.rel) k) :
    ∃ r, Frontier.Valid (HasseAdj P.code.rel) r k ∧
      Zone (HasseAdj P.code.rel) r k (group P i) ∅ := by
  obtain ⟨D⟩ := h
  obtain ⟨a,re,tr,anti,lin,edges,small⟩ := Frontier.complete _ k D
  let r := fun x y => a x y && decide (x ∈ group P i ↔ y ∈ group P i)
  have iffR (x y) : r x y ↔ a x y ∧ (x ∈ group P i ↔ y ∈ group P i) := by
    simp only [r,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨r,⟨fun x => (iffR x x).mpr ⟨re x,Iff.rfl⟩,?_,?_,?_,?_,?_⟩,
    ⟨by simp,by simp,fun x hx y ry => ((iffR y x).mp ry).2.mpr hx,?_⟩⟩
  · intro x y z xy yz
    obtain ⟨u,hx⟩ := (iffR x y).mp xy
    obtain ⟨v,hy⟩ := (iffR y z).mp yz
    exact (iffR x z).mpr ⟨tr _ _ _ u v,hx.trans hy⟩
  · exact fun x y xy yx => anti _ _ ((iffR x y).mp xy).1 ((iffR y x).mp yx).1
  · intro x y z xy xz
    obtain ⟨u,hx⟩ := (iffR x y).mp xy
    obtain ⟨v,hz⟩ := (iffR x z).mp xz
    exact (lin _ _ _ u v).imp (fun h => (iffR y z).mpr ⟨h,hx.symm.trans hz⟩)
      (fun h => (iffR z y).mpr ⟨h,hz.symm.trans hx⟩)
  · intro x y e
    have same : x ∈ group P i ↔ y ∈ group P i := by
      rw [mem_group,mem_group,label_edge P e]
    exact (edges x y e).imp (fun h => (iffR x y).mpr ⟨h,same⟩)
      (fun h => (iffR y x).mpr ⟨h,same.symm⟩)
  · intro x
    refine (card_le_card ?_).trans (small x)
    intro y hy
    obtain ⟨xy,h⟩ := (Frontier.mem _ _ x y).mp hy
    refine (Frontier.mem _ _ x y).mpr ⟨((iffR x y).mp xy).1,h.imp_right ?_⟩
    rintro ⟨z,zx,e⟩
    exact ⟨z,((iffR z x).mp zx).1,e⟩
  · intro x hx y no e
    have adj : HasseAdj P.code.rel x y := e.elim id Or.symm
    rw [mem_group,label_edge P adj] at hx
    exact (no ((mem_group P i y).mpr hx)).elim

theorem entrance {i k j : ℕ} (hi : i < P.code.N) (hn : (group P i).Nonempty)
    (h : TreewidthLE (HasseAdj P.code.rel) k) (room : (group P i).card ≤ j) :
    ∃ A C T, write Fin.val T ∈ table P k j ∧ Witness P k A C T ∧
      A ∪ C = group P i ∧ (group P i).card = A.card + 1 := by
  classical
  obtain ⟨r,hr,z⟩ := separate P i h
  obtain ⟨A,R,C,za,zr,count,cover,_⟩ := Exact.split hr z hn
  rw [union_empty,union_empty] at cover
  have empty : R = ∅ := by
    rcases R.eq_empty_or_nonempty with e | ne
    · exact e
    have sub : R ⊆ group P i := by rw [← cover]; exact subset_union_right
    have closed : ∀ x ∈ R, ∀ y, HasseAdj P.code.rel x y → y ∈ R := by
      intro x hx y e
      by_contra no
      exact notMem_empty y (zr.boundary x hx y no (.inl e))
    have eq := closed_eq P sub closed ne
    rw [eq] at count
    omega
  rw [empty,card_empty] at count
  rw [empty,union_empty] at cover
  obtain ⟨T,m,t⟩ := present hi hr j A C za cover.le (by omega)
  exact ⟨A,C,T,m,t,cover,by omega⟩

end HasseJump.Frontier.Exact.Blocks
