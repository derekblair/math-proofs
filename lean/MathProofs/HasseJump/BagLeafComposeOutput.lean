import MathProofs.HasseJump.BagLeafComposeStep

/-! # Realizing the rounded output on the local graph

Every stored output admits the exact bag and union of its cell on
the local side. The incoming charges are reserved but no incoming
private vertices are included in this assertion.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Slack Discovery

variable {n k d i : ℕ} {c : Config n} {pool : List (Cell n)}
  {v x y : Cell n} {a : Kids (Cell n)} {w : Discovery.Tree (Cell n)}
  {B S : Area n} {l r : Slot n} {s t : Target n}

def Admits (c : Config n) (S : Area n) (k : ℕ) (v : Cell n) (t : Target n) :=
  (v.bag,v.seen) ∈ targetRows c.graph c.localBag S k t

def Offers (c : Config n) (S B : Area n) (k : ℕ) (x : Cell n) (l : Slot n) :=
  Branch c.graph c.localBag S B k (x.bag,x.seen) l

theorem Admits.root (h : Admits c S k v s) (eq : v.seen = c.localBag) :
    v.bag ∈ Leaf.roots c.graph c.localBag S k s :=
  mem_image.mpr ⟨_,mem_filter.mpr ⟨h,eq⟩,rfl⟩

theorem Admits.off {A : Area n} (h : Admits c A k x s)
    (sym : ∀ u z, c.graph u z = c.graph z u) (off : ¬ active B S x = true) :
    Offers c S B k x none := by
  rw [active,decide_eq_true_eq] at off
  exact ⟨row_hidden sym h,not_not.mp off⟩

theorem Admits.keep (h : Admits c c.outgoing k x x.out.target)
    (sym : ∀ u z, c.graph u z = c.graph z u) (B : Area n) :
    Offers c c.outgoing B k x ((Interior.keep B c.outgoing x).map Head.target) := by
  unfold Interior.keep
  split
  · exact h
  rename_i off
  exact h.off sym off

theorem emit (sym : ∀ u z, c.graph u z = c.graph z u)
    (ok : graphOK c v x y) (fit : v.bag.card ≤ k+1) (cost : (v.bag \ S).card ≤ i)
    (a : Offers c S v.bag k x l) (b : Offers c S v.bag k y r) :
    Admits c S k v (expandAt (v.bag ∩ S) i l r) := by
  obtain ⟨sub,eq,al,ar,apart⟩ := ok
  unfold Admits
  rw [eq]
  exact expand_row sym (mem_filter.mpr ⟨mem_powerset.mpr sub,rfl,cost,fit⟩)
    a b al ar apart

theorem empty_output (c : Config n) (k : ℕ) :
    Admits c c.outgoing k blank blank.out.target :=
  row_terminal (B := ∅) (C := ∅) (i := 0) (by simp [choices])

theorem output_step (sym : ∀ u z, c.graph u z = c.graph z u) (cap : c.cap = k+1)
    (m : a ∈ (system c pool).rules v)
    (hl : Ready c.price c.cap (left a).out) (hr : Ready c.price c.cap (right a).out)
    (p : Admits c c.outgoing k (left a) (left a).out.target)
    (q : Admits c c.outgoing k (right a) (right a).out.target) :
    Admits c c.outgoing k v v.out.target := by
  obtain ⟨ok,_,fit,_⟩ := fired_test m
  have cost : (v.bag \ c.outgoing).card ≤ amountOut c v := by
    have h := (rounded_spec (S := c.outgoing) (c.price (v.bag ∩ c.outgoing)) fit).1
    unfold raw at h
    unfold amountOut
    exact le_trans (by omega) h
  have base : Admits c c.outgoing k v (rawTarget c v (left a) (right a)) :=
    emit sym ok (by omega) cost (p.keep sym v.bag) (q.keep sym v.bag)
  exact (output_spec m hl hr).2.1.rows sym base

theorem output_admits (sym : ∀ u z, c.graph u z = c.graph z u) (cap : c.cap = k+1)
    (h : Builds (system c pool) d v w) : Admits c c.outgoing k v v.out.target := by
  induction h with
  | old _ ih => exact ih
  | tip _ m =>
    exact output_step sym cap m (blank_ready c) (blank_ready c)
      (empty_output c k) (empty_output c k)
  | one _ m b ih =>
    exact output_step sym cap m (output_ready b) (blank_ready c) ih
      (empty_output c k)
  | two _ m f g il ir => exact output_step sym cap m (output_ready f) (output_ready g) il ir

theorem output_root (sym : ∀ u z, c.graph u z = c.graph z u) (cap : c.cap = k+1)
    (hit : v ∈ roots c pool s t) :
    v.bag ∈ Leaf.roots c.graph c.localBag c.outgoing k v.out.target := by
  obtain ⟨⟨_,_,h⟩,eq,_⟩ := mem_roots.mp hit
  exact (output_admits sym cap h).root eq

end HasseJump.Frontier.Detour.Leaf.Port.Interior
