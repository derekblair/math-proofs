import MathProofs.Erdos151.RamseyLocalNumbering

/-! For large batches partition on the first two row masks.
The second coordinate is clipped to make the projection valid
even without a bound on the order or on the masks. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last

def key (xs : Graph) := xs.headD 0 * 2097152 + min (xs.getD 1 0) 2097151

def bandRows (g : Graph) (k d t lo hi : ℕ) :=
  let upper := if hi = 0 then 0 else (hi-1)/2097152+1
  (chunk g k d t (lo/2097152) upper (allRows g)).filter fun xs =>
    decide (lo ≤ key xs ∧ (hi = 0 ∨ key xs < hi))

def Band (P : Graph → Prop) (k d t n : ℕ) (g : Graph) (lo hi : ℕ) : Prop :=
  ∀ xs ∈ completions g k d t, lo ≤ key xs → (hi = 0 ∨ key xs < hi) → Image P g n xs

variable {P : Graph → Prop} {k d t n lo mid hi : ℕ} {g : Graph}

theorem band (gs : List (Good P)) (codes : List ℕ)
    (ok : aligned g n (gs.map Subtype.val) (bandRows g k d t lo hi) codes = true) :
    Band P k (d+1) t n g lo hi := by
  intro xs i l r
  have sub : validTests g (allRows g) = true := by
    unfold validTests
    apply List.all_eq_true.mpr
    intro z m
    exact decide_eq_true m
  refine from_list (gs := gs) (lookup ok ?_)
  unfold bandRows
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true ⟨l,r⟩⟩
  apply mem_chunk (lo := lo/2097152) (hi := if hi = 0 then 0 else (hi-1)/2097152+1) sub xs i
  · unfold key at l
    omega
  unfold key at r
  split <;> omega

theorem bandJoin (a : Band P k d t n g lo mid) (b : Band P k d t n g mid hi) :
    Band P k d t n g lo hi := by
  intro xs i l r
  rcases lt_or_ge (key xs) mid with u|u
  · exact a xs i l (.inr u)
  exact b xs i u r

theorem bandFinish (a : Band P k d t n g 0 0) : Step P k d t n g :=
  fun xs i => a xs i (Nat.zero_le _) (.inl rfl)

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last
