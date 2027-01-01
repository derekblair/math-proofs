import MathProofs.HasseJump.BagSelectExchange

/-! # Two copies of a rooted decomposition at a separation

Keep the names on the chosen side. A separator name appears at a node
precisely when it occurred somewhere in that node's original subtree.
This extends each separator name up to the root in both copies.
-/

namespace HasseJump.Frontier.Detour.Select.Fatness
open Guide Finset

variable {n : ℕ} {G : Fin n → Fin n → Bool} {D X Q : Area n} {g : GuideTree n}

def copy (D X : Area n) : GuideTree n → GuideTree n
  | .tip Z => .tip ((Z ∩ D) ∪ (Z ∩ X))
  | .fork Z l r => .fork ((Z ∩ D) ∪ ((Z ∪ (l.names ∪ r.names)) ∩ X))
      (copy D X l) (copy D X r)

def joined (D X : Area n) (g : GuideTree n) :=
  GuideTree.fork X (copy D X g) (copy Dᶜ X g)

theorem copy_bag (D X : Area n) (g : GuideTree n) :
    (copy D X g).bag = (g.bag ∩ D) ∪ (g.names ∩ X) := by cases g <;> rfl

theorem copy_names (D X : Area n) (g : GuideTree n) :
    (copy D X g).names = g.names ∩ (D ∪ X) := by
  induction g with
  | tip Z =>
    ext x
    simp only [copy, GuideTree.names, mem_union, mem_inter]
    tauto
  | fork Z l r il ir =>
    ext x
    simp only [copy, GuideTree.names, il, ir, mem_union, mem_inter]
    tauto

theorem copy_at (D X : Area n) (g : GuideTree n) (p : List Bool) :
    (copy D X g).at p = (g.at p).map (copy D X) := by
  induction g generalizing p with
  | tip Z => cases p <;> simp [copy]
  | fork Z l r il ir =>
    cases p with
    | nil => rfl
    | cons b p => cases b with
      | false => exact il p
      | true => exact ir p

theorem copy_linked (D X : Area n) (link : g.Linked) : (copy D X g).Linked := by
  induction g with
  | tip => trivial
  | fork Z l r il ir =>
    obtain ⟨ll, lr, zl, zr, apart⟩ := link
    have attach (k : GuideTree n) (lift : Z ∩ k.names ⊆ k.bag) :
        ((Z ∩ D) ∪ ((Z ∪ (l.names ∪ r.names)) ∩ X)) ∩ (copy D X k).names ⊆
          (copy D X k).bag := by
      rw [copy_names, copy_bag]
      intro x hx
      obtain ⟨parent, child⟩ := mem_inter.mp hx
      have m := (mem_inter.mp child).1
      rcases mem_union.mp parent with a | b
      · obtain ⟨z, d⟩ := mem_inter.mp a
        exact mem_union_left _ (mem_inter.mpr ⟨lift (mem_inter.mpr ⟨z, m⟩), d⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨m, (mem_inter.mp b).2⟩)
    rw [copy, GuideTree.Linked]
    refine ⟨il ll, ir lr, attach l zl, attach r zr, ?_⟩
    rw [copy_names, copy_names]
    intro x hx
    obtain ⟨a, b⟩ := mem_inter.mp hx
    obtain ⟨m, side⟩ := mem_inter.mp a
    have z := apart (mem_inter.mpr ⟨m, (mem_inter.mp b).1⟩)
    rcases mem_union.mp side with d | s
    · exact mem_union_left _ (mem_inter.mpr ⟨z, d⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ z, s⟩)

/-- The copy of each original bag retains its entire closed side. -/
theorem copy_bags (D X : Area n) (m : Q ∈ g.bags) :
    ∃ R ∈ (copy D X g).bags, Q ∩ (D ∪ X) ⊆ R := by
  induction g with
  | tip Z =>
    rw [show Q = Z from mem_singleton.mp m, copy, GuideTree.bags]
    refine ⟨_, mem_singleton_self _, ?_⟩
    intro x hx
    obtain ⟨z, side⟩ := mem_inter.mp hx
    exact mem_union.mpr ((mem_union.mp side).imp (fun d => mem_inter.mpr ⟨z, d⟩)
      (fun s => mem_inter.mpr ⟨z, s⟩))
  | fork Z l r il ir =>
    rw [copy, GuideTree.bags]
    rcases mem_insert.mp m with rfl | m
    · refine ⟨_, mem_insert_self _ _, ?_⟩
      intro x hx
      obtain ⟨z, side⟩ := mem_inter.mp hx
      exact mem_union.mpr ((mem_union.mp side).imp (fun d => mem_inter.mpr ⟨z, d⟩)
        (fun s => mem_inter.mpr ⟨mem_union_left _ z, s⟩))
    rcases mem_union.mp m with a | b
    · obtain ⟨R, u, v⟩ := il a
      exact ⟨R, mem_insert_of_mem (mem_union_left _ u), v⟩
    obtain ⟨R, u, v⟩ := ir b
    exact ⟨R, mem_insert_of_mem (mem_union_right _ u), v⟩

theorem joined_spec (h : Guards G D X) (sym : ∀ x y, G x y = G y x)
    (link : g.Linked) (all : g.names = univ) (edges : g.Covers G) :
    (joined D X g).Linked ∧ (joined D X g).names = univ ∧ (joined D X g).Covers G := by
  refine ⟨?_, ?_, ?_⟩
  · rw [joined, GuideTree.Linked]
    refine ⟨copy_linked D X link, copy_linked Dᶜ X link, ?_, ?_, ?_⟩
    · rw [copy_bag, all]
      exact fun x hx => mem_union_right _ (mem_inter.mpr ⟨mem_univ x, (mem_inter.mp hx).1⟩)
    · rw [copy_bag, all]
      exact fun x hx => mem_union_right _ (mem_inter.mpr ⟨mem_univ x, (mem_inter.mp hx).1⟩)
    rw [copy_names, copy_names]
    intro x hx
    simp only [mem_inter, mem_union, mem_compl] at hx
    tauto
  · ext x
    simp only [joined, GuideTree.names, copy_names, all, mem_union, mem_inter, mem_univ, mem_compl]
    tauto
  intro u _ v _ e
  rw [joined, GuideTree.bags]
  obtain ⟨Q, m, a, b⟩ := edges u (all.symm ▸ mem_univ u) v (all.symm ▸ mem_univ v) e
  have sides : (u ∈ D ∪ X ∧ v ∈ D ∪ X) ∨ (u ∈ Dᶜ ∪ X ∧ v ∈ Dᶜ ∪ X) := by
    by_cases i : u ∈ D <;> by_cases j : v ∈ D
    · exact .inl ⟨mem_union_left _ i, mem_union_left _ j⟩
    · have := h u i v j e
      simp only [mem_union, mem_compl]
      tauto
    · have := h v j u i ((sym u v) ▸ e)
      simp only [mem_union, mem_compl]
      tauto
    exact .inr ⟨mem_union_left _ (mem_compl.mpr i), mem_union_left _ (mem_compl.mpr j)⟩
  rcases sides with ⟨i, j⟩ | ⟨i, j⟩
  · obtain ⟨R, r, sub⟩ := copy_bags D X m
    exact ⟨R, mem_insert_of_mem (mem_union_left _ r), sub (mem_inter.mpr ⟨a, i⟩),
      sub (mem_inter.mpr ⟨b, j⟩)⟩
  obtain ⟨R, r, sub⟩ := copy_bags Dᶜ X m
  exact ⟨R, mem_insert_of_mem (mem_union_right _ r), sub (mem_inter.mpr ⟨a, i⟩),
    sub (mem_inter.mpr ⟨b, j⟩)⟩

end HasseJump.Frontier.Detour.Select.Fatness
