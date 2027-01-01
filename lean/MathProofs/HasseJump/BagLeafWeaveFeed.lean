import MathProofs.HasseJump.BagLeafSynchronize
import MathProofs.HasseJump.BagLeafWeaveSocket

/-! # Routing an input through the ordered successors of one local position -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k : ℕ} {L A B : Area n} {p q s a b : Slot n} {g l r : GuideTree n}

def body (p : Slot n) := p.getD (.tip ∅ 0)

def Feed (L A : Area n) (k : ℕ) (p : Slot n) (g : GuideTree n) :=
  Realizes L A k (body p) g ∧ g.Linked ∧ g.names ⊆ L

structure Divide (L A : Area n) (k : ℕ) (a b : Slot n) (g l r : GuideTree n) : Prop where
  left : Feed L A k a l
  right : Feed L A k b r
  gate : Gate g.bag l r
  names : g.names = g.bag ∪ (l.names ∪ r.names)
  cover : Keeps g (.fork g.bag l r)

theorem Divide.swap (d : Divide L A k a b g l r) : Divide L A k b a g r l := by
  refine ⟨d.right,d.left,d.gate.swap,by rw [d.names,union_comm l.names],?_⟩
  intro W m
  obtain ⟨Q,h,t⟩ := d.cover W m
  exact ⟨Q,by rw [GuideTree.bags,union_comm]; exact h,t⟩

theorem split_tip {D : Area n} (_sub : D ⊆ L) :
    Divide L A k none none (.tip D) (.tip ∅) (.tip ∅) := by
  have z : Feed L A k none (.tip ∅) := ⟨pad,trivial,empty_subset _⟩
  refine ⟨z,z,by simp [Gate,GuideTree.names,GuideTree.bag],
    by simp [GuideTree.names,GuideTree.bag],?_⟩
  intro W h
  rw [show W = D from mem_singleton.mp h]
  exact ⟨D,mem_insert_self _ _,subset_rfl⟩

theorem split_fork {D : Area n} (ll : Realizes L A k (body a) l)
    (lr : Realizes L A k (body b) r) (ok : (GuideTree.fork D l r).Linked)
    (sub : (GuideTree.fork D l r).names ⊆ L) : Divide L A k a b (.fork D l r) l r :=
  ⟨⟨ll,ok.1,first_sub.trans sub⟩,⟨lr,ok.2.1,second_sub.trans sub⟩,ok.2.2,rfl,.refl _⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
