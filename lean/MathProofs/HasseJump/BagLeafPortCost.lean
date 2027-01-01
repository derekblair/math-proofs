import MathProofs.HasseJump.BagLeafSize

/-! # Size of an unfolded local profile derivation

The labels can include arbitrary input positions and an output record.
A first derivation refers only to earlier labels. A unary step uses
an empty padding tip which does not count as a position. A retained
child must contribute a name outside the parent bag.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port
open Finset Guide

variable {n D : ℕ} {B U : Area n} {g l r : GuideTree n} {α : Type}

inductive First (stamp : α → Fin D) : α → GuideTree n → ℕ → Prop where
  | tip (v B) : First stamp v (.tip B) 1
  | one {v x B l i} : First stamp x l i → stamp x < stamp v → ¬ l.names ⊆ B →
      First stamp v (.fork B l (.tip ∅)) (i+1)
  | two {v x y B l r i j} : First stamp x l i → First stamp y r j →
      stamp x < stamp v → stamp y < stamp v → ¬ l.names ⊆ B → ¬ r.names ⊆ B →
      First stamp v (.fork B l r) (i+j+1)

def credits (g : GuideTree n) := max 1 (charge (row g))

theorem child_credits (up : B ∩ l.names ⊆ l.bag) (fresh : ¬ l.names ⊆ B) :
    credits l ≤ (l.names \ B).card := by
  refine max_le ?_ (card_le_card ?_)
  · obtain ⟨x,m,h⟩ := not_subset.mp fresh
    exact card_pos.mpr ⟨x,mem_sdiff.mpr ⟨m,h⟩⟩
  intro x m
  obtain ⟨i,j⟩ := mem_sdiff.mp m
  exact mem_sdiff.mpr ⟨i,fun b => j (up (mem_inter.mpr ⟨b,i⟩))⟩

theorem below_credits (link : (GuideTree.fork B l r).Linked) :
    (l.names \ B).card + (r.names \ B).card ≤ credits (.fork B l r) := by
  have dis : Disjoint (l.names \ B) (r.names \ B) :=
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2
      (link.2.2.2.2 (mem_inter.mpr ⟨(mem_sdiff.mp i).1,(mem_sdiff.mp j).1⟩))
  rw [← card_union_of_disjoint dis,← union_sdiff_distrib]
  exact (card_le_card (sdiff_subset_sdiff (show l.names ∪ r.names ⊆ B ∪ (l.names ∪ r.names)
    from subset_union_right) subset_rfl)).trans (le_max_right _ _)

theorem First.size {stamp : α → Fin D} {v : α} {m : ℕ}
    (p : First stamp v g m) (link : g.Linked) :
    m ≤ ((stamp v).val+1) * credits g := by
  induction p with
  | tip =>
    rw [Nat.succ_mul]
    exact (le_max_left _ _).trans (Nat.le_add_left _ _)
  | @one v x B l i _ earlier fresh ih =>
    have sub := (child_credits link.2.2.1 fresh).trans
      ((Nat.le_add_right _ _).trans (below_credits link))
    rw [Nat.succ_mul]
    exact Nat.add_le_add ((ih link.1).trans (Nat.mul_le_mul earlier sub)) (le_max_left _ _)
  | @two v x y B l r i j _ _ ex ey fl fr il ir =>
    have sum := (Nat.add_le_add (child_credits link.2.2.1 fl)
      (child_credits link.2.2.2.1 fr)).trans (below_credits link)
    rw [Nat.succ_mul]
    apply Nat.add_le_add _ (le_max_left _ _)
    have left := (il link.1).trans (Nat.mul_le_mul_right (credits l)
      (show (stamp x).val + 1 ≤ (stamp v).val from ex))
    have right := (ir link.2.1).trans (Nat.mul_le_mul_right (credits r)
      (show (stamp y).val + 1 ≤ (stamp v).val from ey))
    apply (Nat.add_le_add left right).trans
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ sum

theorem First.bound {stamp : α → Fin D} {v : α} {m : ℕ}
    (p : First stamp v g m) (link : g.Linked) (sub : g.names ⊆ U) :
    m ≤ D * max 1 U.card :=
  (p.size link).trans (Nat.mul_le_mul (stamp v).isLt
    (max_le_max le_rfl (card_le_card (sdiff_subset.trans sub))))

end HasseJump.Frontier.Detour.Leaf.Port
