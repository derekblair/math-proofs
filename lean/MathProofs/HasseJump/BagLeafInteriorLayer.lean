import MathProofs.HasseJump.BagLeafInteriorDepth

/-! # Output depth along every successful derivation -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Discovery Slack

variable {n d : ℕ} {c : Config n} {pool : List (Cell n)}
  {v x y : Cell n} {t : Discovery.Tree (Cell n)} {k : Kids (Cell n)}

structure Bounded (c : Config n) (v : Cell n) : Prop where
  sub : v.bag ⊆ v.seen
  face : mask v.out = v.bag ∩ c.outgoing
  ready : Ready c.price c.cap v.out
  layer : Layer c (level c.outgoing v + 1) v.out

theorem blank_bound (c : Config n) : Bounded c blank :=
  ⟨Subset.rfl,by simp [blank,mask],blank_ready c,.tip (blank_ready c)⟩

theorem sent_mask (p : Area n → ℕ) (K : ℕ) (C : Area n) (i : ℕ)
    (a b : Option (Head n)) : mask (send p K C i a b) = C := by
  have h (x : Head n) : mask (Head.unary (p C) K C i x) = C := by
    cases x with
    | tip => rfl
    | fork =>
      simp only [Head.unary]
      split <;> rfl
  cases a <;> cases b <;> first | rfl | exact h _

theorem next_layer (ok : graphOK c v x y) (eq : v.out = output c v x y)
    (ready : Ready c.price c.cap v.out) (a : Bounded c x) (b : Bounded c y) :
    Bounded c v := by
  obtain ⟨_,seen,leftOK,rightOK,sep⟩ := ok
  have sub : v.bag ⊆ v.seen := by rw [seen]; exact subset_union_left
  have l : x.seen ⊆ v.seen := by rw [seen]; exact subset_union_left.trans subset_union_right
  have r : y.seen ⊆ v.seen := by rw [seen]; exact subset_union_right.trans subset_union_right
  have hl : v.bag ∩ x.seen ⊆ x.bag := (of_decide_eq_true leftOK).1
  have hr : v.bag ∩ y.seen ⊆ y.bag := (of_decide_eq_true rightOK).1
  obtain ⟨le,h⟩ := drops (S := c.outgoing) l hl a.sub sub
  obtain ⟨re,j⟩ := drops (S := c.outgoing) r hr b.sub sub
  refine ⟨sub,by rw [eq,output,sent_mask],ready,?_⟩
  rw [eq,output,keep,keep] at ready ⊢
  by_cases m : active v.bag c.outgoing x = true
  · by_cases f : active v.bag c.outgoing y = true
    · rw [ite_eq_left m,ite_eq_left f,send] at ready ⊢
      have dl := split_drop le (fun e => (h e).2) r sep f
      have dr := split_drop re (fun e => (j e).2) l (by rw [inter_comm]; exact sep) m
      exact .fork ready (a.layer.mono dl) (b.layer.mono dr)
    rw [ite_eq_left m,ite_eq_right f,send] at ready ⊢
    exact a.layer.unary le (fun e => a.face.trans (h e).1) ready
  by_cases f : active v.bag c.outgoing y = true
  · rw [ite_eq_right m,ite_eq_left f,send] at ready ⊢
    exact b.layer.unary re (fun e => b.face.trans (j e).1) ready
  rw [ite_eq_right m,ite_eq_right f,send] at ready ⊢
  exact .tip ready

theorem bounded (h : Builds (system c pool) d v t) : Bounded c v := by
  induction h with
  | old _ ih => exact ih
  | tip _ m =>
    obtain ⟨ok,_,_,_,_,eq⟩ := fired_test m
    exact next_layer ok eq (output_spec m (blank_ready c) (blank_ready c)).1
      (blank_bound c) (blank_bound c)
  | one _ m _ ih =>
    obtain ⟨ok,_,_,_,_,eq⟩ := fired_test m
    exact next_layer ok eq (output_spec m ih.ready (blank_ready c)).1 ih (blank_bound c)
  | two _ m _ _ il ir =>
    obtain ⟨ok,_,_,_,_,eq⟩ := fired_test m
    exact next_layer ok eq (output_spec m il.ready ir.ready).1 il ir

end HasseJump.Frontier.Detour.Leaf.Port.Interior
