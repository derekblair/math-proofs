import MathProofs.Erdos151.RamseyPackedCuts
import MathProofs.Erdos151.RamseySpokeBound

/-! Pass a property of the numbered graph to the next deletion.
The low ten bits index a local list. Different intervals of the same
search need not use the same list or even the same numbering. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local
open Finset

abbrev Graph := List ℕ
abbrev Good (P : Graph → Prop) := {g : Graph // P g}

def Image (P : Graph → Prop) (g : Graph) (n : ℕ) (xs : List ℕ) : Prop :=
  ∃ a, P a ∧ a.length = n ∧ ∃ order, matchesOrder g xs a order = true

def Part (P : Graph → Prop) (k d t n : ℕ) (g : Graph) (lo hi : ℕ) : Prop :=
  Between (completions g k d t) (Image P g n) lo hi

def Step (P : Graph → Prop) (k d t n : ℕ) (g : Graph) : Prop :=
  ∀ xs ∈ completions g k d t, Image P g n xs

variable {P : Graph → Prop} {k d t n lo mid hi : ℕ} {g xs : Graph}

theorem from_list {gs : List (Good P)}
    (ok : Numbered g n (gs.map Subtype.val) xs) : Image P g n xs := by
  obtain ⟨a,i,len,ord⟩ := ok
  obtain ⟨u,_,eq⟩ := List.mem_map.mp i
  exact ⟨a,eq ▸ u.property,len,ord⟩

theorem full (gs : List (Good P)) (codes : List ℕ)
    (ok : verify g k d t n (gs.map Subtype.val) codes = true) : Step P k d t n g := by
  unfold verify at ok
  exact fun _ i => from_list (gs := gs) (lookup ok i)

theorem part (gs : List (Good P)) (codes : List ℕ)
    (ok : aligned g n (gs.map Subtype.val) (chunk g k d t lo hi (allRows g)) codes = true) :
    Part P k (d+1) t n g lo hi := by
  have sub : validTests g (allRows g) = true := by
    unfold validTests
    apply List.all_eq_true.mpr
    intro z i
    exact decide_eq_true i
  exact fun ys i l r => from_list (gs := gs)
    (lookup ok (mem_chunk (lo := lo) (hi := hi) sub ys i l r))

theorem join (a : Part P k d t n g lo mid) (b : Part P k d t n g mid hi) :
    Part P k d t n g lo hi :=
  Between.join a b

theorem finish (a : Part P k d t n g 0 0) : Step P k d t n g :=
  fun ys i => a ys i (Nat.zero_le _) (.inl rfl)

def Each (P : Graph → Prop) (gs : Family) : Prop := ∀ a ∈ gs, P a

theorem cons {gs : Family} (i : P g) (j : Each P gs) : Each P (g :: gs) := by
  intro a m
  rcases List.mem_cons.mp m with e|u
  · exact e.symm ▸ i
  exact j a u

theorem nil : Each P [] := fun _ i => (List.not_mem_nil i).elim

theorem append {ls rs : Family} (a : Each P ls) (b : Each P rs) : Each P (ls ++ rs) :=
  fun g i => (List.mem_append.mp i).elim (a g) (b g)

def Seven (g : Graph) := spokeCheck 7 6 g = true

/-- Only this table at 26/75 needs the full six-row test. -/
def Next.sixTable : Graph :=
  [11141120, 5570560, 25182496, 37782032, 2102408, 1058884, 38293536, 25468944,
   38285316, 25440264, 1722384, 2458656, 164688, 82848, 2139204, 1071240,
   58730498, 54531073, 34081410, 17040705, 35685410, 17844241, 8520010,
   4260485, 2818692, 1507656]

/-- Keep the seven-row check for the order-25 family and the exceptional
order-26 table. Every other order-26 table excludes even six rows. -/
def Next.threshold (g : Graph) : ℕ := if g.length = 26 ∧ g ≠ Next.sixTable then 6 else 7

def Next.NoSeven (g : Graph) := spokeCheck 7 (Next.threshold g) g = true

theorem Next.threshold_le (g : Graph) : Next.threshold g ≤ 7 := by
  unfold Next.threshold
  split <;> omega

/-- The same 20-vertex numbering works for either cross-edge count. -/
def Inner (g : Graph) := Step Seven 6 5 23 26 g ∧ Step Next.NoSeven 6 5 24 26 g

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local
