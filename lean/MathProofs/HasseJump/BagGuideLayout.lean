import MathProofs.HasseJump.BagGuideRecover

/-! # From a usable guide to a layout

Give each name to its highest bag. A node below a parent bag P receives the
region of all its names off P. The two child regions are disjoint and every
edge from one of them stays within the child's names, so the bag of the
node covers both cuts. New names of an ordinary bag form singleton leaves.
An additional leaf keeps its private part as a single block. Suppress empty
regions before forming a fork, reserving an empty leaf for the empty graph.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour Select

variable {n : ℕ} {G : Fin n → Fin n → Bool} {b p t : ℕ} {A B P X : Area n}

/-- The leaves partition their region, with a crossing cover at each edge.
Empty graphs are handled separately. -/
def Tree.Proper (G : Fin n → Fin n → Bool) (b p : ℕ) : Tree n → Prop
  | .leaf C => C.Nonempty ∧ C.card ≤ p
  | .fork l r => Disjoint (region l) (region r) ∧ Thin G b (region l) ∧
      Thin G b (region r) ∧ l.Proper G b p ∧ r.Proper G b p

def Tree.blocks : Tree n → Finset (Area n)
  | .leaf C => {C}
  | .fork l r => l.blocks ∪ r.blocks

theorem Tree.Proper.select {tr : Tree n} (h : tr.Proper G b p) :
    Layout G b tr.blocks (region tr) ∧ ∀ C ∈ tr.blocks, C.card ≤ p := by
  induction tr with
  | leaf C =>
    refine ⟨.leaf (mem_singleton_self _), ?_⟩
    intro D hd
    rw [show D = C from mem_singleton.mp hd]
    exact h.2
  | fork l r il ir =>
    obtain ⟨_, hl, hr, pl, pr⟩ := h
    obtain ⟨ll, sl⟩ := il pl
    obtain ⟨lr, sr⟩ := ir pr
    refine ⟨.fork hl hr (Layout.mono ll subset_union_left)
      (Layout.mono lr subset_union_right), ?_⟩
    intro C hc
    exact (mem_union.mp hc).elim (sl C) (sr C)

/-- During construction an empty region contributes no child. -/
def Packs (G : Fin n → Fin n → Bool) (b p : ℕ) (D : Area n) :=
  D = ∅ ∨ ∃ tr : Tree n, region tr = D ∧ tr.Proper G b p

theorem Packs.block (small : A.card ≤ p) : Packs G b p A := by
  rcases eq_empty_or_nonempty A with h | h
  · exact .inl h
  exact .inr ⟨.leaf A, rfl, h, small⟩

theorem Packs.join (l : Packs G b p A) (r : Packs G b p B) (apart : Disjoint A B)
    (ha : Thin G b A) (hb : Thin G b B) : Packs G b p (A ∪ B) := by
  rcases l with e | ⟨u, rfl, pu⟩
  · rwa [e, empty_union]
  rcases r with e | ⟨v, rfl, pv⟩
  · rw [e, union_empty]
    exact .inr ⟨u, rfl, pu⟩
  exact .inr ⟨.fork u v, rfl, apart, ha, hb, pu, pv⟩

theorem thin_of_small (h : A.card ≤ b) : Thin G b A :=
  ⟨A, fun _ hu _ _ _ => Or.inl hu, h⟩

theorem Packs.ordinary (pos : 1 ≤ p) (small : A.card ≤ b) : Packs G b p A := by
  induction A using Finset.induction_on with
  | empty => exact .inl rfl
  | insert x A hx ih =>
    rw [card_insert_of_notMem hx] at small
    rw [← singleton_union]
    exact Packs.join (Packs.block (by simpa using pos)) (ih (by omega))
      (disjoint_singleton_left.mpr hx) (thin_of_small (by simp; omega))
      (thin_of_small (by omega))

namespace GuideTree

variable {g l r : GuideTree n}

theorem subset_names_of_bag (h : X ∈ g.bags) : X ⊆ g.names := by
  induction g with
  | tip C => rw [show X = C from mem_singleton.mp h]; exact subset_rfl
  | fork C l r il ir =>
    rcases mem_insert.mp h with rfl | h
    · exact subset_union_left
    rcases mem_union.mp h with h | h
    · exact fun _ hx => mem_union_right _ (mem_union_left _ (il h hx))
    exact fun _ hx => mem_union_right _ (mem_union_right _ (ir h hx))

/-- Every outgoing edge of a private name is covered within this subtree. -/
def Inside (G : Fin n → Fin n → Bool) (P : Area n) (g : GuideTree n) :=
  ∀ x ∈ g.names \ P, ∀ y, G x y = true → ∃ C ∈ g.bags, x ∈ C ∧ y ∈ C

theorem Inside.guard (h : g.Inside G P) : Guards G (g.names \ P) P := by
  intro x hx y hy e
  obtain ⟨C, hc, _, hyc⟩ := h x hx y e
  right
  by_contra off
  exact hy (mem_sdiff.mpr ⟨subset_names_of_bag hc hyc, off⟩)

/-- An edge at a private child name cannot be covered by the fork or its sibling. -/
theorem Inside.child (h : g.Inside G P) (names : g.names = X ∪ (l.names ∪ r.names))
    (bags : g.bags = insert X (l.bags ∪ r.bags)) (lift : P ∩ g.names ⊆ X)
    (apart : l.names ∩ r.names ⊆ X) : l.Inside G X := by
  intro x hx y e
  obtain ⟨hl, off⟩ := mem_sdiff.mp hx
  have mem : x ∈ g.names := by rw [names]; exact mem_union_right _ (mem_union_left _ hl)
  have fresh : x ∉ P := fun hp => off (lift (mem_inter.mpr ⟨hp, mem⟩))
  obtain ⟨C, hc, hxc, hyc⟩ := h x (mem_sdiff.mpr ⟨mem, fresh⟩) y e
  rw [bags] at hc
  rcases mem_insert.mp hc with eq | hc
  · exact (off (eq ▸ hxc)).elim
  rcases mem_union.mp hc with hc | hc
  · exact ⟨C, hc, hxc, hyc⟩
  exact (off (apart (mem_inter.mpr ⟨hl, subset_names_of_bag hc hxc⟩))).elim

theorem packs (pos : 1 ≤ p) (links : g.Linked) (size : g.Sized t p P)
    (lift : P ∩ g.names ⊆ g.bag) (edges : g.Inside G P) :
    Packs G (5*t+1) p (g.names \ P) := by
  induction g generalizing P with
  | tip C =>
    rcases size with h | h
    · exact Packs.ordinary pos ((card_le_card sdiff_subset).trans h)
    exact Packs.block h
  | fork C l r il ir =>
    obtain ⟨ll, lr, upL, upR, both⟩ := links
    obtain ⟨small, sl, sr⟩ := size
    have el : l.Inside G C := edges.child (r := r) rfl rfl lift both
    have er : r.Inside G C := edges.child (r := l)
      (by rw [GuideTree.names, union_comm l.names])
      (by rw [GuideTree.bags, union_comm l.bags]) lift (by rw [inter_comm]; exact both)
    have dh : Disjoint (l.names \ C) (r.names \ C) := by
      refine disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 ?_
      exact both (mem_inter.mpr ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩)
    have kids := (il ll sl upL el).join (ir lr sr upR er) dh
      ⟨C, el.guard, small⟩ ⟨C, er.guard, small⟩
    have guard : Guards G ((l.names \ C) ∪ (r.names \ C)) C := by
      intro x hx y hy e
      rcases mem_union.mp hx with h | h
      · exact el.guard x h y (fun m => hy (mem_union_left _ m)) e
      exact er.guard x h y (fun m => hy (mem_union_right _ m)) e
    have decomp : (fork C l r).names \ P = (C \ P) ∪ ((l.names \ C) ∪ (r.names \ C)) := by
      ext x
      have hu : x ∈ P → x ∈ C ∪ (l.names ∪ r.names) → x ∈ C :=
        fun hp hm => lift (mem_inter.mpr ⟨hp, hm⟩)
      simp only [GuideTree.names, mem_sdiff, mem_union] at hu ⊢
      tauto
    rw [decomp]
    have low : (C \ P).card ≤ 5*t+1 := (card_le_card sdiff_subset).trans small
    refine (Packs.ordinary pos low).join kids ?_ (thin_of_small low) ⟨C, guard, small⟩
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_union.mp hy with h | h <;> exact (mem_sdiff.mp h).2 (mem_sdiff.mp hx).1

theorem Usable.packs (h : g.Usable G t p) (all : g.names = univ) (pos : 1 ≤ p) :
    Packs G (5*t+1) p univ := by
  have inside : g.Inside G ∅ := fun x hx y e =>
    h.2.1 x (mem_sdiff.mp hx).1 y (by rw [all]; exact mem_univ _) e
  have out := GuideTree.packs pos h.2.2.1 (Sized.root h.1 h.2.2.2)
    (by simp) inside
  rwa [all, sdiff_empty] at out

/-- At the root use one empty leaf if there are no names. -/
theorem Usable.layout (h : g.Usable G t p) (all : g.names = univ) (pos : 1 ≤ p) :
    ∃ L, Layout G (5*t+1) L univ ∧ ∀ C ∈ L, C.card ≤ p := by
  rcases h.packs all pos with empty | ⟨tr, eq, proper⟩
  · refine ⟨{univ}, .leaf (mem_singleton_self _), ?_⟩
    intro C hc
    rw [show C = univ from mem_singleton.mp hc, empty, card_empty]
    exact Nat.zero_le _
  exact ⟨tr.blocks, eq ▸ proper.select.1, proper.select.2⟩

end GuideTree
end HasseJump.Frontier.Detour.Guide
