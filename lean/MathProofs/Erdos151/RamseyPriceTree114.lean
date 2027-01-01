import MathProofs.Erdos151.RamseyPocket113

/-! Check each priced mask by following just its path through the row search.
For the lower bound, cover all independent masks by supersets. Splitting at i
discards i on one side and its neighbors on the other. A leaf need not be
independent. Its charge is a lower bound on the charge of every submask. -/
namespace Erdos151.PriceTree114
open ActiveCuts.RowMasks PocketPrices110

abbrev Entry := List ℕ × ℕ × List (ℕ × ℕ)

def seek (g : List ℕ) (x q : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, s => a == x && s == q && (List.range g.length).all b.testBit
  | k+1, a, b, s =>
    if x.testBit k then
      !b.testBit k && seek g x q k (a ||| 2^k) ((b ||| 2^k) ||| g.getD k 0) (s+1)
    else seek g x q k a b s

variable {g : List ℕ} {x q k a b s : ℕ}

theorem seek_mem (ok : seek g x q k a b s = true) : (x,q) ∈ walk true g k a b s := by
  induction k generalizing a b s with
  | zero =>
    simp only [seek, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl,rfl⟩,all⟩ := ok
    simp [walk,all]
  | succ k ih =>
    rw [walk,List.mem_append]
    rw [seek] at ok
    split at ok
    · obtain ⟨free,rest⟩ := Bool.and_eq_true_iff.mp ok
      right
      rw [ite_eq_right (by simpa using free : b.testBit k ≠ true)]
      exact ih rest
    exact .inl (ih ok)

def graphCheck (g : List ℕ) : Bool :=
  (List.range g.length).all fun i =>
    (List.range g.length).all fun j =>
      (g.getD i 0).testBit j == ((g.getD j 0).testBit i && i != j)

/-- The invariant is about raw masks. No graph numbering is required. -/
structure Valid (g : List ℕ) (k a b : ℕ) : Prop where
  range : ∀ i, a.testBit i = true → k ≤ i ∧ i < g.length
  free : ∀ i, a.testBit i = true → ∀ j, a.testBit j = true → (g.getD i 0).testBit j = false
  block : ∀ i, a.testBit i = true → ∀ j, (g.getD i 0).testBit j = true → b.testBit j = true

theorem Valid.take (h : Valid g (k+1) a b) (ok : graphCheck g = true)
    (lt : k < g.length) (unblocked : b.testBit k ≠ true) :
    Valid g k (a ||| 2^k) ((b ||| 2^k) ||| g.getD k 0) := by
  have symm (i j) (u : i < g.length) (v : j < g.length) :
      (g.getD i 0).testBit j = ((g.getD j 0).testBit i && i != j) := by
    exact eq_of_beq (List.all_eq_true.mp
      (List.all_eq_true.mp ok i (List.mem_range.mpr u)) j (List.mem_range.mpr v))
  have clear (i) (m : a.testBit i = true) : (g.getD i 0).testBit k = false :=
    Bool.eq_false_iff.mpr fun e => unblocked (h.block i m k e)
  constructor
  · intro i m
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at m
    rcases m with m|rfl
    · have := h.range i m
      omega
    exact ⟨le_rfl,lt⟩
  · intro i m j n
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at m n
    rcases m with m|rfl <;> rcases n with n|rfl
    · exact h.free i m j n
    · exact clear i m
    · rw [symm _ _ lt (h.range j n).2,clear j n,Bool.false_and]
    · simpa using symm _ _ lt lt
  · intro i m j e
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at m ⊢
    rcases m with m|rfl
    · exact .inl (.inl (h.block i m j e))
    exact .inr e

theorem valid_walk (ok : graphCheck g = true) (le : k ≤ g.length) (h : Valid g k a b)
    {z : ℕ × ℕ} (m : z ∈ walk true g k a b s) : ∃ w, Valid g 0 z.1 w := by
  induction k generalizing a b s with
  | zero =>
    rw [walk] at m
    split at m
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨b,h⟩
    exact (List.not_mem_nil m).elim
  | succ k ih =>
    rw [walk,List.mem_append] at m
    rcases m with m|m
    · exact ih (by omega) ⟨fun i p => by have := h.range i p; omega,h.free,h.block⟩ m
    split at m
    next => exact (List.not_mem_nil m).elim
    next e => exact ih (by omega) (h.take ok (by omega) e) m

def Below (x u : ℕ) := ∀ i, x.testBit i = true → u.testBit i = true

theorem cheaper {u : ℕ} (h : Below x u) (ps : List (ℕ × ℕ)) : price u ps ≤ price x ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    obtain ⟨a,w⟩ := p
    rw [price,price]
    apply Nat.add_le_add _ ih
    split
    next e =>
      have miss : a &&& x = 0 := by
        by_contra ne
        obtain ⟨i,m⟩ := Nat.exists_testBit_of_ne_zero ne
        rw [Nat.testBit_and,Bool.and_eq_true] at m
        have bit : (a &&& u).testBit i = true := by
          rw [Nat.testBit_and,Bool.and_eq_true]
          exact ⟨m.1,h i m.2⟩
        simp [e] at bit
      simp [miss]
    exact Nat.zero_le _

inductive Tree where
  | leaf
  | fork (i : ℕ) (skip keep : Tree)

def cut (u v : ℕ) := u &&& (u ^^^ v)

def Tree.check (t : Entry) : Tree → ℕ → Bool
  | .leaf, u => decide (t.2.1 ≤ price u t.2.2)
  | .fork i l r, u => l.check t (cut u (2^i)) && r.check t (cut u (t.1.getD i 0))

theorem Tree.lower {t : Entry} (h : Valid t.1 0 x b) (tree : Tree) {u : ℕ}
    (sub : Below x u) (ok : tree.check t u = true) : t.2.1 ≤ price x t.2.2 := by
  induction tree generalizing u with
  | leaf => exact (of_decide_eq_true ok).trans (cheaper sub _)
  | fork i l r left right =>
    rw [check,Bool.and_eq_true] at ok
    by_cases m : x.testBit i = true
    · apply right _ ok.2
      intro j n
      rw [cut,Nat.testBit_and,Nat.testBit_xor,sub j n,h.free i m j n]
      rfl
    apply left _ ok.1
    intro j n
    have ne : i ≠ j := by rintro rfl; exact m n
    simp [cut,sub j n,ne]

def verify (q : ℕ) (t : Entry) (tree : Tree) : Bool :=
  graphCheck t.1 && (t.2.2.all fun p => seek t.1 p.1 q t.1.length 0 0 0) &&
    tree.check t (2^t.1.length-1)

theorem checked {t : Entry} {tree : Tree} (ok : verify q t tree = true) :
    (∀ p ∈ t.2.2, (p.1,q) ∈ rows t.1) ∧ ∀ z ∈ rows t.1, t.2.1 ≤ price z.1 t.2.2 := by
  simp only [verify,Bool.and_eq_true] at ok
  refine ⟨fun p m => seek_mem (List.all_eq_true.mp ok.1.2 p m),?_⟩
  intro z m
  obtain ⟨w,h⟩ := valid_walk ok.1.1 le_rfl
    (show Valid t.1 t.1.length 0 0 from ⟨by simp,by simp,by simp⟩) m
  exact tree.lower h (fun i j => by simp [(h.range i j).2]) ok.2

end Erdos151.PriceTree114
