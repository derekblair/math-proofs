import URMPostorderBagRegion
import URMPostorderTerminalSearch
import URMPostorderColor

namespace URMSeparator.Tree

variable {adj : Adj} {U W s : List Nat} {k z : Nat} {d l r : Bags}

private theorem light (hw : W ⊆ U) (hn : W.Nodup) (len : W.length = 3*k+1)
    (big : 2*k < (hit W (.bag s z l r)).length)
    (a : (hit W l).length ≤ 2*k) (b : (hit W r).length ≤ 2*k) (x : Nat) :
    (W.filter fun y => decide (y ∉ (U.filter fun v => decide (v ∈ s)) ∧
        side l r y = side l r x)).length ≤ 2*k := by
  have nd := hn.sublist (List.filter_sublist (p := fun y =>
    decide (y ∉ (U.filter fun v => decide (v ∈ s)) ∧ side l r y = side l r x)))
  by_cases xl : x ∈ l.verts
  · refine Nat.le_trans (nd.length_le_of_subset ?_) a
    intro y hy
    simp [side,xl] at hy
    exact List.mem_filter.mpr ⟨hy.1,decide_eq_true hy.2.2.1⟩
  by_cases xr : x ∈ r.verts
  · refine Nat.le_trans (nd.length_le_of_subset ?_) b
    intro y hy
    simp [side,xr] at hy
    exact List.mem_filter.mpr ⟨hy.1,decide_eq_true hy.2.2.2⟩
  let p := fun v => decide (v ∈ (bag s z l r).verts)
  have sum := (List.filter_append_perm p W).length_eq
  rw [List.length_append] at sum
  change 2*k < (W.filter p).length at big
  refine Nat.le_trans (nd.length_le_of_subset (l₂ := W.filter fun v => !p v) ?_) (by omega)
  intro y hy
  simp [side,xl,xr] at hy
  have ys : y ∉ s := hy.2.1.resolve_left (fun m => m (hw hy.1))
  exact List.mem_filter.mpr ⟨hy.1,by simp [p,verts,ys,hy.2.2.1,hy.2.2.2]⟩

/-- Restrict only the chosen bag to U. The original witness works
unchanged for all induced subproblems. -/
theorem Witness.separator (w : Witness adj U k d) (hu : U.Nodup)
    (hw : W ⊆ U) (hn : W.Nodup) (len : W.length = 3*k+1) :
    ∃ D p, TerminalSearch.search adj U W k = some (D,p) := by
  cases e : TerminalSearch.search adj U W k with
  | some dp => exact ⟨dp.1,dp.2,rfl⟩
  | none =>
    have full : hit W d = W :=
      List.filter_eq_self.mpr (fun _ m => decide_eq_true (w.vertices (hw m)))
    obtain ⟨s,z,l,r,g,h,big,a,b⟩ := heavy w.good w.local_edges
      (W := W) (by rw [full]; omega)
    let D := U.filter fun v => decide (v ∈ s)
    have nd : D.Nodup := hu.sublist List.filter_sublist
    have sub : D ⊆ s := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
    have localEq : ∀ x ∈ U, ∀ y ∈ U, adj x y = true → x ∉ D → y ∉ D →
        side l r x = side l r y := by
      intro x hx y hy edge nx ny
      exact constant_side g h hx hy edge
        (fun m => nx (List.mem_filter.mpr ⟨hx,decide_eq_true m⟩))
        (fun m => ny (List.mem_filter.mpr ⟨hy,decide_eq_true m⟩))
    obtain ⟨p,v⟩ := TerminalSearch.of_classes (side l r) hn len nd
      List.filter_sublist.subset (Nat.le_trans (nd.length_le_of_subset sub) g.1)
      localEq (fun x _ _ => light hw hn len big a b x)
    exact False.elim (TerminalSearch.failed hu hw e v)

end URMSeparator.Tree

#print axioms URMSeparator.Tree.Witness.separator
