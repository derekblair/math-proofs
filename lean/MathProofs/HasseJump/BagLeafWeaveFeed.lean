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

theorem divide {i : ℕ} (f : Core L A k (expandAt B i a b) g) (ok : g.Linked) (sub : g.names ⊆ L) :
    ∃ l r, Divide L A k a b g l r := by
  cases a <;> cases b <;> simp only [expandAt] at f
  · cases f
    exact ⟨_,_,split_tip sub⟩
  · cases f with
    | fork _ x y => exact ⟨_,_,(split_fork (a := some _) (b := none) x y ok sub).swap⟩
  · cases f with
    | fork _ x y => exact ⟨_,_,split_fork x y ok sub⟩
  cases f with
  | fork _ x y => exact ⟨_,_,split_fork x y ok sub⟩

theorem route (ok : follows s p q = true) (hl : Reads p a) (hr : Reads q b)
    (f : Core L A k (body (consume s a b)) g) (link : g.Linked) (sub : g.names ⊆ L) :
    ∃ l r, Divide L A k a b g l r := by
  cases s with
  | none =>
    have eq : p = none ∧ q = none := by cases p <;> cases q <;> simp [follows] at ok ⊢
    obtain ⟨rfl,rfl⟩ := eq
    cases hl
    cases hr
    change Core L A k (.tip ∅ 0) g at f
    cases f
    exact ⟨_,_,split_tip sub⟩
  | some u => exact divide (a := a) (b := b) (B := u.mask) (i := load (some u)) f link sub

/-- This elimination rule works also for an inactive slot. Its padding
can carry private branches but contributes no name at the root. -/
theorem Feed.induct {P : GuideTree n → Prop} (f : Feed L A k (consume s a b) g)
    (ok : follows s p q = true) (hl : Reads p a) (hr : Reads q b)
    (base : ∀ {x y z}, Feed L A k (consume s a b) x → Divide L A k a b x y z → P x)
    (step : ∀ {x y D}, Feed L A k (consume s a b) (.fork D x y) →
      Feed L A k (consume s a b) x → Small k y → y.names ∩ A ⊆ D → P x → P (.fork D x y)) :
    P g := by
  let Q := fun z => Feed L A k (consume s a b) z → P z
  refine (peel (P := Q) f.1 ?_ ?_ ?_) f
  · intro x core u
    obtain ⟨_,_,d⟩ := route ok hl hr core u.2.1 u.2.2
    exact base u d
  · intro x y fx sm off ih u
    have z : Feed L A k (consume s a b) x := ⟨fx,u.2.1.1,first_sub.trans u.2.2⟩
    exact step u z sm off (ih z)
  intro C i l r D x y _ _ fx w ih u
  have z : Feed L A k (consume s a b) x := ⟨fx,u.2.1.1,first_sub.trans u.2.2⟩
  exact step u z (small w) (by rw [boundary w,Target.boundary]; exact empty_subset _) (ih z)

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
