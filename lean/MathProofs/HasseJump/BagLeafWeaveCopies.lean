import MathProofs.HasseJump.BagLeafWeavePair

/-! # Synchronizing two comparisons at a repeated local bag -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n : ℕ} {c : Config n} {B F : Area n}
  {p q a b : Slot n} {s t z : Target n}

structure Position (c : Config n) (B F : Area n) (s t z : Target n) : Prop where
  bag : B ⊆ c.localBag
  seen : B ⊆ F
  stays : allows c.graph c.localBag B (B,F) = true
  first : s.mask = B ∩ c.first
  second : t.mask = B ∩ c.second
  out : z.mask = B ∩ c.outgoing
  room : Room c B (load (some s)) (load (some t)) (load (some z))
  left : live s = decide (¬ F ∩ c.first ⊆ B)
  right : live t = decide (¬ F ∩ c.second ⊆ B)
  up : live z = decide (¬ F ∩ c.outgoing ⊆ B)
  ok : Padded z

theorem copy_out {A : Area n} (mask : z.mask = B ∩ A) (up : live z = decide (¬ F ∩ A ⊆ B)) :
    Raises (expandAt (B ∩ A) (load (some z)) (pruneAt A B F z) none) z := by
  rw [← mask]
  have e : pruneAt A B F z = if live z then some z else none := by
    rw [up]
    by_cases h : F ∩ A ⊆ B <;> simp [pruneAt,h]
  rw [e]
  cases z with
  | tip => exact .refl _
  | fork => exact .left le_rfl (.refl _)

theorem prepend_copy (w : Position c B F s t z)
    (mp : Matches p s) (mq : Matches q t) (cp : Copies p s a) (cq : Copies q t b)
    (use : live s = true ∨ live t = true)
    (ih : Achieves c B F a b z) : Achieves c B F p q z := by
  have fresh : ¬ F ⊆ B := by
    intro all
    rcases use with h | h
    · exact (of_decide_eq_true (w.left.symm.trans h)) (inter_subset_left.trans all)
    exact (of_decide_eq_true (w.right.symm.trans h)) (inter_subset_left.trans all)
  obtain ⟨x,m,mB,mF,ma,mb,h⟩ := ih
  have l := twig_keep m (B := B) (p := a) (q := b) (t := z) (by rw [mF]; exact fresh)
    (by rw [mB,mF]; exact w.stays)
    (by rw [active,mF]; exact cp.2.1.trans w.left)
    (by rw [active,mF]; exact cq.2.1.trans w.right) ma mb h
  rw [mF] at l
  exact join_twigs w.room w.bag (by rw [union_empty,union_eq_right.mpr w.seen])
    (by simp) ⟨fun v hv => (mp.top.1 v hv).trans w.first,mp.top.2⟩
    ⟨fun v hv => (mq.top.1 v hv).trans w.second,mq.top.2⟩ l
    (twig_blank c (empty_subset _)) cp.2.2 cq.2.2 w.ok (copy_out w.out w.up)

theorem align_position (w : Position c B F s t z)
    (base : ∀ p q, Matches p s → Matches q t → ¬ Extra p s → ¬ Extra q t →
      Achieves c B F p q z)
    (mp : Matches p s) (mq : Matches q t) : Achieves c B F p q z := by
  suffices ∀ d p q, weight p + weight q < d → Matches p s → Matches q t →
      Achieves c B F p q z from this _ _ _ (Nat.lt_succ_self _) mp mq
  intro d
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro a b bound ha hb
    by_cases left : Extra a s
    · obtain ⟨x,cx,sm,hl⟩ := left
      obtain ⟨y,cy,le⟩ := hb.wait
      exact prepend_copy w ha hb cx cy (.inl hl) (ih x y (by omega) cx.1 cy.1)
    by_cases right : Extra b t
    · obtain ⟨y,cy,sm,hr⟩ := right
      obtain ⟨x,cx,le⟩ := ha.wait
      exact prepend_copy w ha hb cx cy (.inr hr) (ih x y (by omega) cx.1 cy.1)
    exact base a b ha hb left right

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
