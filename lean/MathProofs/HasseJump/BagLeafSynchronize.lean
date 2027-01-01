import MathProofs.HasseJump.BagLeafOverlay

/-! # A joint decomposition from two realizations

Each hidden branch returns at its old occurrence. Zip the retained
forks in order. An old covering bag on either side need only survive
as a subset, so no clique assumption on the intersection is needed.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port
open Finset Guide

variable {n k : ℕ} {U V A B : Area n}
  {g h l r : GuideTree n} {s t : Target n}

theorem first_sub : l.names ⊆ (GuideTree.fork B l r).names :=
  subset_union_left.trans subset_union_right

theorem second_sub : r.names ⊆ (GuideTree.fork B l r).names :=
  subset_union_right.trans subset_union_right

theorem Joined.hidden_right {z : GuideTree n} {d : ℕ} (p : Joined k d g h z)
    (v : (GuideTree.fork h.bag h r).Linked) (sm : Small k r) (off : r.names ∩ A ⊆ h.bag)
    (share : g.names ∩ (GuideTree.fork h.bag h r).names ⊆ A) :
    Joined k d g (.fork h.bag h r) (.fork z.bag z r) := by
  apply Joined.swap
  apply p.swap.hide v sm off
  rw [inter_comm]
  exact (inter_subset_inter subset_rfl second_sub).trans share

theorem zip_fixed {s t : Target n} {g h : GuideTree n} (m : Mate k s t) (a : Fixed U A k s g) (b : Fixed V A k t h)
    (left : g.Linked) (right : h.Linked) (share : g.names ∩ h.names ⊆ A) :
    ∃ z, Joined k (volume s) g h z := by
  let fuel := forks g + forks h
  have room : forks g + forks h ≤ fuel := le_rfl
  clear_value fuel
  induction fuel generalizing s t g h with
  | zero =>
    cases a with
    | fork | hide => simp only [forks] at room; omega
    | @tip W _ _ f =>
      cases m with
      | tip cap =>
        cases b with
        | hide => simp only [forks] at room; omega
        | @tip D _ _ q =>
          refine ⟨.tip (W ∪ D),rfl,rfl,trivial,small_tip.mpr (joint_cap f q cap),?_,?_,rfl⟩
          · intro X i
            rw [mem_singleton.mp i]
            exact ⟨_,mem_singleton_self _,subset_union_left⟩
          intro X i
          rw [mem_singleton.mp i]
          exact ⟨_,mem_singleton_self _,subset_union_right⟩
  | succ fuel ih =>
    cases a with
    | hide f sm off =>
      obtain ⟨_,p⟩ := ih m f b left.1 right
        ((inter_subset_inter first_sub subset_rfl).trans share) (by simp only [forks] at room ⊢; omega)
      exact ⟨_,p.hide left sm off ((inter_subset_inter second_sub subset_rfl).trans share)⟩
    | @tip W _ _ f =>
      cases m with
      | tip cap =>
        cases b with
        | @tip D _ _ q =>
          refine ⟨.tip (W ∪ D),rfl,rfl,trivial,small_tip.mpr (joint_cap f q cap),?_,?_,rfl⟩
          · intro X i
            rw [mem_singleton.mp i]
            exact ⟨_,mem_singleton_self _,subset_union_left⟩
          intro X i
          rw [mem_singleton.mp i]
          exact ⟨_,mem_singleton_self _,subset_union_right⟩
        | hide base sm off =>
          obtain ⟨_,p⟩ := ih (.tip cap) (.tip f) base left right.1
            ((inter_subset_inter subset_rfl first_sub).trans share) (by simp only [forks] at room ⊢; omega)
          exact ⟨_,p.hidden_right right sm off share⟩
    | fork f fl fr =>
      cases m with
      | fork cap ml mr =>
        cases b with
        | fork q ql qr =>
          obtain ⟨_,p⟩ := ih ml fl ql left.1 right.1
            ((inter_subset_inter first_sub first_sub).trans share) (by simp only [forks] at room ⊢; omega)
          obtain ⟨_,z⟩ := ih mr fr qr left.2.1 right.2.1
            ((inter_subset_inter second_sub second_sub).trans share) (by simp only [forks] at room ⊢; omega)
          exact ⟨_,p.fork z left right share
            ((mem_filter.mp f).2.1.trans (mem_filter.mp q).2.1.symm)
            (boundary_eq ml fl ql) (boundary_eq mr fr qr) (joint_cap f q cap)⟩
        | hide base sm off =>
          obtain ⟨_,p⟩ := ih (.fork cap ml mr) (.fork f fl fr) base left right.1
            ((inter_subset_inter subset_rfl first_sub).trans share) (by simp only [forks] at room ⊢; omega)
          exact ⟨_,p.hidden_right right sm off share⟩

/-- After alignment the net saving is at least one fork per
nonterminal position of the original proposal. -/
theorem Mate.synchronize (m : Mate k s t) (a : Realizes U A k s g) (b : Realizes V A k t h)
    (left : g.Linked) (right : h.Linked) (share : g.names ∩ h.names ⊆ A) :
    ∃ z : GuideTree n, z.bag = g.bag ∪ h.bag ∧ z.names = g.names ∪ h.names ∧
      z.Linked ∧ Small k z ∧ Keeps g z ∧ Keeps h z ∧
      forks z + volume s ≤ forks g + forks h := by
  obtain ⟨_,el,fl⟩ := a
  obtain ⟨_,er,fr⟩ := b
  obtain ⟨_,_,eu,ev,p,bound⟩ := align m el er
  obtain ⟨x,fx,hx,cx⟩ := lift_fixed eu fl left
  obtain ⟨y,fy,hy,cy⟩ := lift_fixed ev fr right
  obtain ⟨z,j⟩ := zip_fixed p fx fy hx.linked hy.linked (by rw [hx.names,hy.names]; exact share)
  refine ⟨z,by rw [j.root,hx.root,hy.root],by rw [j.names,hx.names,hy.names],
    j.linked,j.small,hx.keeps.trans j.first,hy.keeps.trans j.second,?_⟩
  have := j.count
  have := p.same.2.2
  omega

end HasseJump.Frontier.Detour.Leaf.Port
