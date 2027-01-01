import MathProofs.Erdos151.RamseyTie105

/-! A certificate checks all retained lists in a band of two masks,
including every residual tie. An empty code list still needs a proof. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Tie105
open PackedCuts PackedCuts.Local PackedCuts.Local.Last

def Goal (cuts : Window) (P : Graph → Prop) (k n a e d c : ℕ) (g : Graph) : Prop :=
  ∀ xs ∈ completions g k d (e-(c+d)),
    keep cuts n a e d c g xs = true → Image P g n xs

def Interval (cuts : Window) (P : Graph → Prop) (k n a e d c : ℕ) (g : Graph)
    (lo hi : ℕ) : Prop :=
  ∀ xs ∈ completions g k d (e-(c+d)),
    lo ≤ key xs → (hi = 0 ∨ key xs < hi) → keep cuts n a e d c g xs = true → Image P g n xs

variable {cuts : Window} {P : Graph → Prop} {k n a e d c lo mid hi : ℕ} {g : Graph}

theorem part (gs : List (Good P)) (codes : List ℕ)
    (ok : aligned g n (gs.map Subtype.val)
      ((bandRows g k d (e-(c+(d+1))) lo hi).filter (keep cuts n a e (d+1) c g)) codes = true) :
    Interval cuts P k n a e (d+1) c g lo hi := by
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

theorem join (left : Interval cuts P k n a e d c g lo mid)
    (right : Interval cuts P k n a e d c g mid hi) : Interval cuts P k n a e d c g lo hi := by
  intro xs i l r
  rcases lt_or_ge (key xs) mid with u|u
  · exact left xs i l (.inr u)
  exact right xs i u r

theorem finish (ok : Interval cuts P k n a e d c g 0 0) : Goal cuts P k n a e d c g :=
  fun xs i => ok xs i (Nat.zero_le _) (.inl rfl)

end Erdos151.ActiveCuts.RowMasks.CutSearch.Tie105
