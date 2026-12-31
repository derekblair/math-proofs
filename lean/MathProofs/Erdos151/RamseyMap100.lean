import MathProofs.Erdos151.RamseyGuard100
import MathProofs.Erdos151.RamseyTwoMasks

/-! Check the images of the minimum lists in disjoint intervals of the
first two masks. A rejected list needs no map. The decision that a list
can be dropped is made on the original slots, before any permutation. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Map100
open Slots99

def keep (a e d c : ℕ) (g xs : Graph) : Bool :=
  decide (∀ i ∈ slots g xs,
    2*c + 2*(d*d) + a*degree g xs i + 2*total g xs i ≤
      2*e + 2*(degree g xs i * degree g xs i) + a*d)

def Goal (P : Graph → Prop) (k n a e d c : ℕ) (g : Graph) : Prop :=
  ∀ xs ∈ completions g k d (e-(c+d)),
    (∀ i ∈ slots g xs, Rank99.rank a e d c (degree g xs i) (total g xs i)) →
      Image P g n xs

def Interval (P : Graph → Prop) (k n a e d c : ℕ) (g : Graph) (lo hi : ℕ) : Prop :=
  ∀ xs ∈ completions g k d (e-(c+d)),
    lo ≤ key xs → (hi = 0 ∨ key xs < hi) → keep a e d c g xs = true → Image P g n xs

variable {P : Graph → Prop} {k n a e d c lo mid hi : ℕ} {g : Graph}

theorem part (gs : List (Good P)) (codes : List ℕ)
    (ok : aligned g n (gs.map Subtype.val)
      ((bandRows g k d (e-(c+(d+1))) lo hi).filter (keep a e (d+1) c g)) codes = true) :
    Interval P k n a e (d+1) c g lo hi := by
  intro xs i l r pass
  have sub : validTests g (allRows g) = true := by
    unfold validTests
    apply List.all_eq_true.mpr
    intro z m
    exact decide_eq_true m
  refine from_list (gs := gs) (lookup ok (List.mem_filter.mpr ⟨?_,pass⟩))
  unfold bandRows
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true ⟨l,r⟩⟩
  apply mem_chunk (lo := lo/2097152) (hi := if hi = 0 then 0 else (hi-1)/2097152+1) sub xs i
  · unfold key at l
    omega
  unfold key at r
  split <;> omega

theorem join (left : Interval P k n a e d c g lo mid)
    (right : Interval P k n a e d c g mid hi) : Interval P k n a e d c g lo hi := by
  intro xs i l r
  rcases lt_or_ge (key xs) mid with u|u
  · exact left xs i l (.inr u)
  exact right xs i u r

theorem finish (ok : Interval P k n a e d c g 0 0) : Goal P k n a e d c g := by
  intro xs i h
  apply ok xs i (Nat.zero_le _) (.inl rfl)
  unfold keep
  unfold Rank99.rank at h
  exact decide_eq_true h

/-- Join bounded groups of input tables without iterating over the
entire family in the kernel for each local lookup. -/
def Span (Q : Graph → Prop) (table : ℕ → Graph) (l h : ℕ) : Prop :=
  ∀ i, l ≤ i → i < h → Q (table i)

variable {Q : Graph → Prop} {table : ℕ → Graph}

theorem single (h : Q (table lo)) : Span Q table lo (lo+1) := by
  intro i l r
  rwa [show i = lo by omega]

theorem merge (l : Span Q table lo mid) (r : Span Q table mid hi) :
    Span Q table lo hi := by
  intro i u v
  rcases lt_or_ge i mid with a|a
  · exact l i u a
  exact r i a v

theorem each (ok : Span Q table 0 n) : Each Q ((List.range n).map table) := by
  intro x m
  obtain ⟨i,j,rfl⟩ := List.mem_map.mp m
  exact ok i (Nat.zero_le _) (List.mem_range.mp j)

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Map100
