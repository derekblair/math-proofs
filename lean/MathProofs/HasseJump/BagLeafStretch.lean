import MathProofs.HasseJump.BagLeafPort
import MathProofs.HasseJump.BagLeafSize
import MathProofs.HasseJump.BagLeafMove

/-! # Lifting a realization through a further expansion

Copy the root bag, keeping the old tree as the only nonempty child.
All existing hidden branches are used just once. The excess in the
number of forks over the number in the target is unchanged.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port
open Finset Guide

variable {n k : ℕ} {U A B C : Area n} {g h l r x y : GuideTree n} {s t : Target n}

def Keeps (g h : GuideTree n) : Prop :=
  ∀ W ∈ g.bags, ∃ D ∈ h.bags, W ⊆ D

theorem Keeps.refl (g : GuideTree n) : Keeps g g :=
  fun W m => ⟨W,m,subset_rfl⟩

theorem Keeps.trans (p : Keeps g h) (q : Keeps h x) : Keeps g x := by
  intro W m
  obtain ⟨D,d,i⟩ := p W m
  obtain ⟨E,e,j⟩ := q D d
  exact ⟨E,e,i.trans j⟩

theorem Keeps.fork (sub : B ⊆ C) (p : Keeps l x) (q : Keeps r y) :
    Keeps (.fork B l r) (.fork C x y) := by
  intro W m
  rcases mem_insert.mp m with rfl | j
  · exact ⟨C,mem_insert_self _ _,sub⟩
  rcases mem_union.mp j with z | z
  · obtain ⟨D,d,i⟩ := p W z
    exact ⟨D,mem_insert_of_mem (mem_union_left _ d),i⟩
  obtain ⟨D,d,i⟩ := q W z
  exact ⟨D,mem_insert_of_mem (mem_union_right _ d),i⟩

structure Lift (g h : GuideTree n) : Prop where
  root : h.bag = g.bag
  names : h.names = g.names
  linked : h.Linked
  keeps : Keeps g h

theorem Lift.fork (v : (GuideTree.fork B l r).Linked) (a : Lift l x) (b : Lift r y) :
    Lift (.fork B l r) (.fork B x y) := by
  refine ⟨rfl,?_,⟨a.linked,b.linked,?_,?_,?_⟩,Keeps.fork subset_rfl a.keeps b.keeps⟩
  · rw [GuideTree.names,GuideTree.names,a.names,b.names]
  · rw [a.names,a.root]; exact v.2.2.1
  · rw [b.names,b.root]; exact v.2.2.2.1
  rw [a.names,b.names]; exact v.2.2.2.2

theorem Lift.more (p : Lift g h) : Lift g (.fork h.bag h (.tip ∅)) := by
  refine ⟨p.root,?_,⟨p.linked,trivial,inter_subset_left,inter_subset_right,?_⟩,?_⟩
  · rw [GuideTree.names,GuideTree.names,union_empty,union_eq_right.mpr h.bag_subset_names,p.names]
  · simp [GuideTree.names]
  intro W m
  obtain ⟨D,d,i⟩ := p.keeps W m
  exact ⟨D,mem_insert_of_mem (mem_union_left _ d),i⟩

theorem lift_fixed {s t : Target n} {g : GuideTree n} (e : Expansion s t) (f : Fixed U A k s g) (link : g.Linked) :
    ∃ h, Fixed U A k t h ∧ Lift g h ∧ forks h + volume s = forks g + volume t := by
  let fuel := volume t + forks g
  have room : volume t + forks g ≤ fuel := le_rfl
  clear_value fuel
  induction fuel generalizing s t g with
  | zero =>
    cases e with
    | tip => exact ⟨g,f,⟨rfl,rfl,link,.refl _⟩,rfl⟩
    | fork | more => simp only [volume] at room; omega
  | succ fuel ih =>
    cases e with
    | tip => exact ⟨g,f,⟨rfl,rfl,link,.refl _⟩,rfl⟩
    | @more C i a b u z =>
      obtain ⟨h,fit,p,c⟩ := ih z f link (by simp only [volume] at room ⊢; omega)
      have choice : h.bag ∈ choices U A k C i := by rw [p.root]; exact f.root
      exact ⟨_,.fork choice fit (.tip (by simp [choices])),p.more,
        by simp only [forks,volume] at c ⊢; omega⟩
    | fork el er =>
      cases f with
      | fork m fl fr =>
        obtain ⟨_,fa,a,ca⟩ := ih el fl link.1 (by simp only [volume,forks] at room ⊢; omega)
        obtain ⟨_,fb,b,cb⟩ := ih er fr link.2.1 (by simp only [volume,forks] at room ⊢; omega)
        exact ⟨_,.fork m fa fb,.fork link a b,by simp only [forks,volume]; omega⟩
      | @hide _ w z base sm off =>
        obtain ⟨h,fit,p,c⟩ := ih (.fork el er) base link.1 (by simp only [volume,forks] at room ⊢; omega)
        have mask : z.names ∩ A ⊆ h.bag := by rw [p.root]; exact off
        refine ⟨_,.hide fit sm mask,?_,by simp only [forks]; omega⟩
        rw [p.root]
        exact .fork link p ⟨rfl,rfl,link.2.1,.refl _⟩

end HasseJump.Frontier.Detour.Leaf.Port
