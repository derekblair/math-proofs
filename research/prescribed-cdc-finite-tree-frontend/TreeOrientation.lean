import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace MarkedTreeCut.TreeOrientation

open SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V}

noncomputable def rootPath (ht : G.IsTree) (r v : V) : G.Path r v :=
  ⟨(ht.existsUnique_path r v).choose, (ht.existsUnique_path r v).choose_spec.1⟩

noncomputable def depth (ht : G.IsTree) (r v : V) : Nat :=
  (rootPath ht r v).val.length

theorem rootPath_eq (ht : G.IsTree) {r v : V} (p : G.Walk r v)
    (hp : p.IsPath) : (rootPath ht r v).val = p :=
  congrArg Subtype.val (ht.IsAcyclic.path_unique (rootPath ht r v) ⟨p,hp⟩)

theorem depth_self (ht : G.IsTree) (r : V) : depth ht r r = 0 := by
  simp [depth, rootPath_eq ht (.nil : G.Walk r r) .nil]

theorem adjacent_concat (ht : G.IsTree) (r : V) {v w : V} (h : G.Adj v w) :
    (rootPath ht r w).val = (rootPath ht r v).val.concat h ∨
      (rootPath ht r v).val = (rootPath ht r w).val.concat h.symm := by
  let p := rootPath ht r v
  let q := rootPath ht r w
  by_cases hp : v ∈ q.val.support
  · exact Or.inl (ht.IsAcyclic.path_concat p.property q.property h hp)
  · exact Or.inr (ht.IsAcyclic.path_concat q.property p.property h.symm
      (ht.IsAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        p.property q.property h hp))

theorem adjacent_depth (ht : G.IsTree) (r : V) {v w : V} (h : G.Adj v w) :
    depth ht r w = depth ht r v + 1 ∨ depth ht r v = depth ht r w + 1 := by
  rcases adjacent_concat ht r h with h'|h'
  · exact Or.inl (by simpa [depth] using congrArg Walk.length h')
  · exact Or.inr (by simpa [depth] using congrArg Walk.length h')

theorem predecessor_unique (ht : G.IsTree) (r : V) {v x y : V}
    (hx : G.Adj x v) (hy : G.Adj y v)
    (dx : depth ht r v = depth ht r x + 1)
    (dy : depth ht r v = depth ht r y + 1) : x = y := by
  have xc : (rootPath ht r v).val = (rootPath ht r x).val.concat hx := by
    rcases adjacent_concat ht r hx with h|h
    · exact h
    · have h' : depth ht r x = depth ht r v + 1 := by
        simpa [depth] using congrArg Walk.length h
      omega
  have yc : (rootPath ht r v).val = (rootPath ht r y).val.concat hy := by
    rcases adjacent_concat ht r hy with h|h
    · exact h
    · have h' : depth ht r y = depth ht r v + 1 := by
        simpa [depth] using congrArg Walk.length h
      omega
  exact (Walk.concat_inj (xc.symm.trans yc)).choose

private theorem walk_has_last {x y : V} (p : G.Walk x y) :
    x = y ∨ ∃ (u : V) (q : G.Walk x u) (h : G.Adj u y), p = q.concat h := by
  induction p using Walk.concatRec with
  | Hnil => exact Or.inl rfl
  | Hconcat q h _ => exact Or.inr ⟨_,q,h,rfl⟩

theorem predecessor_exists (ht : G.IsTree) {r v : V} (hne : r ≠ v) :
    ∃ x, G.Adj x v ∧ depth ht r v = depth ht r x + 1 := by
  let p := rootPath ht r v
  obtain ⟨x,q,h,heq⟩ := (walk_has_last p.val).resolve_left hne
  have hq : q.IsPath := by
    have hf : (q.concat h).IsPath := heq ▸ p.property
    rw [Walk.concat_eq_append] at hf
    exact hf.of_append_left
  refine ⟨x,h,?_⟩
  have hd := congrArg Walk.length heq
  simp only [Walk.length_concat] at hd
  change p.val.length = (rootPath ht r x).val.length + 1
  rw [rootPath_eq ht q hq, hd]

/-- An arbitrary finite unrooted tree is oriented away from a root by
depth, with exactly one inward edge at each nonroot vertex. -/
theorem predecessor_existsUnique (ht : G.IsTree) {r v : V} (hne : r ≠ v) :
    ∃! x, G.Adj x v ∧ depth ht r v = depth ht r x + 1 := by
  obtain ⟨x,hx,dx⟩ := predecessor_exists ht hne
  exact ⟨x,⟨hx,dx⟩,fun y hy => predecessor_unique ht r hy.1 hx hy.2 dx⟩

theorem depth_lt_card [Fintype V] (ht : G.IsTree) (r v : V) :
    depth ht r v < Fintype.card V :=
  (rootPath ht r v).property.length_lt

noncomputable def children [Fintype V] (ht : G.IsTree) (r v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => G.Adj v w ∧ depth ht r w = depth ht r v+1

theorem mem_children [Fintype V] (ht : G.IsTree) (r v w : V) :
    w ∈ children ht r v ↔ G.Adj v w ∧ depth ht r w = depth ht r v+1 := by
  classical
  simp [children]

theorem children_root [Fintype V] [Fintype (G.neighborSet r)] (ht : G.IsTree) :
    children ht r r = G.neighborFinset r := by
  classical
  ext w
  rw [mem_children, mem_neighborFinset]
  constructor
  · exact And.left
  · intro h
    refine ⟨h,?_⟩
    rcases adjacent_depth ht r h with h'|h'
    · exact h'
    · rw [depth_self] at h'
      omega

theorem children_sdiff_parent [Fintype V] [DecidableEq V] {v x : V}
    [Fintype (G.neighborSet v)] (ht : G.IsTree) (r : V) (hx : G.Adj x v)
    (dh : depth ht r v = depth ht r x+1) :
    children ht r v = G.neighborFinset v \ {x} := by
  classical
  ext w
  simp only [mem_children, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨h,fun e => ?_⟩
    subst w
    omega
  · rintro ⟨h,hn⟩
    rcases adjacent_depth ht r h with h'|h'
    · exact ⟨h,h'⟩
    · exact (hn (predecessor_unique ht r h.symm hx h' dh)).elim

theorem children_card_succ [Fintype V] [DecidableEq V] {r v : V}
    [Fintype (G.neighborSet v)] (ht : G.IsTree) (hne : r ≠ v) :
    (children ht r v).card + 1 = G.degree v := by
  classical
  obtain ⟨x,hx,dx⟩ := predecessor_exists ht hne
  rw [children_sdiff_parent ht r hx dx]
  have hsub : ({x} : Finset V) ⊆ G.neighborFinset v :=
    Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v x).mpr hx.symm)
  simpa using Finset.card_sdiff_add_card_eq_card hsub

#print axioms adjacent_depth
#print axioms predecessor_existsUnique
#print axioms children_card_succ
end MarkedTreeCut.TreeOrientation
