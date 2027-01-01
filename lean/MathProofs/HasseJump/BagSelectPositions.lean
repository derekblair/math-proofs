import MathProofs.HasseJump.BagSelectReroot
import MathProofs.HasseJump.BagSelectToForest
import MathProofs.HasseJump.BagSelectRoot

/-! # Position counts in the two copies

The comparison uses exactly the positions below the artificial root.
The original deficient occurrence is still among them. Positions keep
the same addresses in both copies, even when some labels coincide.
-/

namespace HasseJump.Frontier.Detour.Select.Fatness
open Finset Guide GuideTree

variable {n : ℕ} {g a b u : GuideTree n} {W : Area n} {q : List Bool}

def sizeAt (g : GuideTree n) (p : List Bool) :=
  ((g.at p).map fun t => t.bag.card).getD 0

theorem sizeAt_eq (h : g.at q = some u) : sizeAt g q = u.bag.card := by
  simp [sizeAt, h]

theorem sizeAt_copy (D X : Area n) (h : g.at q = some u) :
    sizeAt (copy D X g) q = (copy D X u).bag.card :=
  sizeAt_eq (by rw [copy_at, h]; rfl)

def below (a b : GuideTree n) :=
  (a.positions.image (List.cons false)) ∪ (b.positions.image (List.cons true))

theorem below_mem (W : Area n) (h : q ∈ below a b) : q ∈ (fork W a b).positions :=
  mem_insert_of_mem h

theorem below_count (W : Area n) (a b : GuideTree n) (j : ℕ) :
    count (below a b) (sizeAt (fork W a b)) j =
      count a.positions (sizeAt a) j + count b.positions (sizeAt b) j := by
  have apart : Disjoint (a.positions.image (List.cons false)) (b.positions.image (List.cons true)) := by
    refine disjoint_left.mpr ?_
    intro p l r
    obtain ⟨s,_,rfl⟩ := mem_image.mp l
    simp at r
  unfold count below
  rw [sum_union apart, sum_image, sum_image]
  · rfl
  · exact fun _ _ _ _ h => (List.cons.inj h).2
  exact fun _ _ _ _ h => (List.cons.inj h).2

theorem tally_count (j : ℕ) (g : GuideTree n) :
    count g.positions (sizeAt g) j = tally j g := by
  induction g with
  | tip W => simp [count, positions, sizeAt, GuideTree.bag, tally]
  | fork W a b ia ib =>
    change count (insert [] (below a b)) (sizeAt (fork W a b)) j = _
    have off : [] ∉ below a b := by simp [below]
    rw [tally, ← ia, ← ib, Nat.add_assoc, ← below_count W]
    unfold count
    rw [sum_insert off]
    rfl

theorem below_tally (W : Area n) (a b : GuideTree n) (j : ℕ) :
    count (below a b) (sizeAt (fork W a b)) j = tally j a + tally j b := by
  rw [below_count, tally_count, tally_count]

theorem copy_positions (D X : Area n) (g : GuideTree n) :
    (copy D X g).positions = g.positions := by
  ext p
  simp [mem_positions, copy_at]

theorem copy_tally (D X : Area n) (j : ℕ)
    (small : (copy D X (fork W a b)).bag.card < j) :
    tally j (copy D X (fork W a b)) =
      count (below a b) (sizeAt (copy D X (fork W a b))) j := by
  rw [copy, GuideTree.bag] at small
  rw [copy, tally, ite_eq_right (ne_of_lt small), zero_add]
  rw [← below_tally ((W ∩ D) ∪ ((W ∪ (a.names ∪ b.names)) ∩ X)) (copy D X a) (copy D X b)]
  simp only [below, copy_positions]

theorem tally_vanish (j : ℕ) (big : n < j) (g : GuideTree n) : tally j g = 0 := by
  have off (W : Area n) : W.card ≠ j := ne_of_lt (lt_of_le_of_lt
    (by simpa using card_le_univ W : W.card ≤ n) big)
  induction g with
  | tip W => simp [tally, off]
  | fork W a b ia ib => simp [tally, off, ia, ib]

end HasseJump.Frontier.Detour.Select.Fatness
