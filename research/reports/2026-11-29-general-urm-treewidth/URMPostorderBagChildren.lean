import URMPostorderBagCut

/-!
A binary variant of separator recursion. W is the extended boundary,
R the remaining interior. Keep the separator in both children, and
group entire surviving components by the color returned by the cut.
-/
namespace URMSeparator.Build

def slice (D : List Nat) (p : Nat → Bool) (b : Bool) (V : List Nat) :=
  V.filter fun x => decide (x ∉ D) && (p x == b)

def border (D : List Nat) (p : Nat → Bool) (b : Bool) (W : List Nat) :=
  D ++ slice D p b W

def top (D W : List Nat) := D ++ W.filter (fun x => decide (x ∉ D))

variable {adj : Adj} {U W R D X I : List Nat} {k x : Nat} {p : Nat → Bool}
  {b : Bool} {l r : Bags}

@[simp] theorem mem_top : x ∈ top D W ↔ x ∈ D ∨ x ∈ W := by
  simp only [top,List.mem_append,List.mem_filter,decide_eq_true_eq]
  by_cases h : x ∈ D <;> simp [h]

@[simp] theorem mem_border :
    x ∈ border D p b W ↔ x ∈ D ∨ x ∈ W ∧ p x = b := by
  simp only [border,slice,List.mem_append,List.mem_filter,decide_eq_true_eq,
    Bool.and_eq_true,beq_iff_eq]
  by_cases h : x ∈ D <;> simp [h]

theorem border_append (D W R : List Nat) (p : Nat → Bool) (b : Bool) :
    border D p b W ++ slice D p b R = border D p b (W ++ R) := by
  simp only [border,slice,List.filter_append,List.append_assoc]

theorem child (hu : U.Nodup) (v : TerminalSearch.Valid adj U W k D p) (b : Bool) :
    (border D p b U).Nodup ∧ border D p b U ⊆ U ∧ (border D p b W).length ≤ 3*k := by
  refine ⟨List.nodup_append.mpr ⟨v.nodup,hu.sublist List.filter_sublist,?_⟩,?_,?_⟩
  · intro x hx y hy eq
    simp [slice] at hy
    exact hy.2.1 (eq ▸ hx)
  · intro x hx
    exact (mem_border.mp hx).elim (fun m => v.sub m) And.left
  · unfold border slice
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add v.size (v.balance b)) (by omega)

theorem consume (D R : List Nat) (p : Nat → Bool) (hn : R.Nodup) :
    (slice D p true R).length + (slice D p false R).length ≤ R.length := by
  rw [← List.length_append]
  have nd : (slice D p true R ++ slice D p false R).Nodup := by
    refine List.nodup_append.mpr ⟨hn.sublist List.filter_sublist,
      hn.sublist List.filter_sublist,?_⟩
    intro x hx y hy eq
    subst y
    simp [slice] at hx hy
    exact Bool.noConfusion (hx.2.2.symm.trans hy.2.2)
  apply nd.length_le_of_subset
  intro x hx
  rcases List.mem_append.mp hx with a|a <;> exact (List.mem_filter.mp a).1

/-- A constructed subtree uses exactly the current vertices and exposes
the requested boundary at its root. -/
structure Result (adj : Adj) (U X : List Nat) (k : Nat) (d : Bags) : Prop where
  tree : Tree.Witness adj U (4*k+1) d
  only : d.verts ⊆ U
  exposed : X ⊆ d.root

theorem single (adj : Adj) (sub : X ⊆ U) (small : U.length ≤ 3*k+1) :
    Result adj U X k (.bag U 0 .empty .empty) := by
  constructor
  · constructor
    · exact ⟨by omega,trivial,trivial,Tree.link_empty _ _,Tree.link_empty _ _⟩
    · simp [Tree.verts]
    · exact fun _ a _ b _ => .inl ⟨a,b⟩
  · simp [Tree.verts]
  · exact sub

private theorem linked
    (a : Result adj (border D p b U) (border D p b W) k l)
    (c : Result adj (border D p (!b) U) (border D p (!b) W) k r) :
    Tree.link (top D W) l r := by
  intro x xl other
  have m := mem_border.mp (a.only xl)
  have atTop : x ∈ top D W := by
    rcases other with h|h
    · exact h
    apply mem_top.mpr
    rcases m with dx|⟨_,eq⟩
    · exact .inl dx
    rcases mem_border.mp (c.only h) with dx|⟨_,eq'⟩
    · exact .inl dx
    cases b <;> simp [eq] at eq'
  refine ⟨atTop,a.exposed (mem_border.mpr ?_)⟩
  rcases mem_top.mp atTop with dx|wx
  · exact .inl dx
  exact m.imp_right (fun h => ⟨wx,h.2⟩)

theorem combine (z : Nat) (sub : X ⊆ W) (hw : W ⊆ U) (len : W.length = 3*k+1)
    (v : TerminalSearch.Valid adj U W k D p)
    (a : Result adj (border D p true U) (border D p true W) k l)
    (c : Result adj (border D p false U) (border D p false W) k r) :
    Result adj U X k (.bag (top D W) z l r) := by
  have wide : (top D W).length ≤ 4*k+1 := by
    unfold top
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add v.size (List.length_filter_le _ _)) (by omega)
  have childSub (b : Bool) : border D p b U ⊆ U := by
    intro x hx
    exact (mem_border.mp hx).elim (fun m => v.sub m) And.left
  refine ⟨⟨⟨wide,a.tree.good,c.tree.good,linked a c,linked c a⟩,?_,?_⟩,?_,?_⟩
  · intro x hx
    apply List.mem_append_right
    have inSide : x ∈ border D p (p x) U := mem_border.mpr (.inr ⟨hx,rfl⟩)
    cases e : p x <;> rw [e] at inSide
    · exact List.mem_append_right _ (c.tree.vertices inSide)
    · exact List.mem_append_left _ (a.tree.vertices inSide)
  · intro x hx y hy edge
    have together : ∃ b, x ∈ border D p b U ∧ y ∈ border D p b U := by
      by_cases dx : x ∈ D
      · exact ⟨p y,mem_border.mpr (.inl dx),mem_border.mpr (.inr ⟨hy,rfl⟩)⟩
      by_cases dy : y ∈ D
      · exact ⟨p x,mem_border.mpr (.inr ⟨hx,rfl⟩),mem_border.mpr (.inl dy)⟩
      exact ⟨p y,mem_border.mpr (.inr ⟨hx,v.agree x hx y hy edge dx dy⟩),
        mem_border.mpr (.inr ⟨hy,rfl⟩)⟩
    obtain ⟨b,bx,by'⟩ := together
    cases b
    · exact .inr (.inr (c.tree.edges _ bx _ by' edge))
    · exact .inr (.inl (a.tree.edges _ bx _ by' edge))
  · intro x hx
    rw [Tree.verts,List.mem_append,List.mem_append] at hx
    rcases hx with m|m|m
    · exact (mem_top.mp m).elim (fun h => v.sub h) (fun h => hw h)
    · exact childSub true (a.only m)
    · exact childSub false (c.only m)
  · exact fun _ m => mem_top.mpr (.inr (sub m))

end URMSeparator.Build

#print axioms URMSeparator.Build.child
#print axioms URMSeparator.Build.consume
#print axioms URMSeparator.Build.combine
