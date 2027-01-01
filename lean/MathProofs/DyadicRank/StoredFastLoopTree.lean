import MathProofs.DyadicRank.StoredFastLoopMerge

/-! Group both directions at each split and keep the final scan of
the chosen identifiers in its own column. -/
namespace DyadicRank.StoredBit.FastLoop

structure Grid where
  peak : ℕ
  data : ℕ → ℕ → Level

def span (xs : List ℕ) : Shore := (xs.headD 0, xs.headD 0 + xs.length)

def rescan (N : Rows) (t : Shore) (u : Run) : Level :=
  one u.chosen.length (inspect N t u.chosen.length u.chosen 0)

def column (N : Rows) (h : ℕ) (t : Shore) (u : Run) (j : ℕ) : Level :=
  if j = h+1 then rescan N t u else u.level j

def splitGrid (N : Rows) (pick : Pick) (h : ℕ) (xs ys : List ℕ)
    (a b : Grid) : Grid :=
  let u := merge N pick (span ys) h xs
  let v := merge N pick (span xs) h ys
  ⟨max (max u.peak v.peak) (max a.peak b.peak), fun
    | 0, j => join (column N h (span ys) u j) (column N h (span xs) v j)
    | i+1, j => join (a.data i j) (b.data i j)⟩

def blank : Grid := ⟨0,fun _ _ => empty⟩

def tree (N : Rows) (pick : Pick) (h : ℕ) : ℕ → List ℕ → Grid
  | 0, _ => blank
  | d+1, xs =>
    if xs.length < 2 then blank else
      splitGrid N pick h (left xs) (right xs)
        (tree N pick h d (left xs)) (tree N pick h d (right xs))

variable {r h d : ℕ} {N : Rows} {pick : Pick} {t : Shore} {xs : List ℕ} {u : Run}

theorem column_bounds (hx : 0 < xs.length) (hu : Good r N xs u) (j : ℕ) :
    Bounds r N xs (column N h t u j) := by
  unfold column
  split
  · have := hu.width
    exact one_bounds t hx hu.pool (by omega)
  · exact hu.bounds j

theorem tree_bounds (hs : selects pick) (hr : 1 ≤ r) (hd : d ≤ h)
    (hx : xs.length ≤ 2^d) (hp : (tree N pick h d xs).peak ≤ r) (i j : ℕ) :
    Bounds r N xs ((tree N pick h d xs).data i j) := by
  induction d generalizing xs i with
  | zero => exact empty_bounds ..
  | succ d ih =>
    rw [tree] at hp ⊢
    split
    · exact empty_bounds ..
    · rename_i hl
      rw [ite_eq_right hl] at hp
      simp only [splitGrid, max_le_iff] at hp
      obtain ⟨hl₁,hl₂,hr₁,hr₂⟩ := half_size (by omega : 2 ≤ xs.length) hx
      have hd' : d ≤ h := by omega
      cases i with
      | zero =>
        have he := Nat.pow_le_pow_right (by decide : 0 < 2) hd'
        have a := merge_good hs hr hl₁ (hl₂.trans he) hp.1.1
        have b := merge_good hs hr hr₁ (hr₂.trans he) hp.1.2
        have hu := column_bounds (h := h) (t := span (right xs)) hl₁ a j
        have hv := column_bounds (h := h) (t := span (left xs)) hr₁ b j
        have hb := hu.append hv
        rw [halves] at hb
        exact hb
      | succ i =>
        have hb := (ih hd' hl₂ hp.2.1 i).append (ih hd' hr₂ hp.2.2 i)
        rw [halves] at hb
        exact hb

/-- The final rescan never overwrites a merge level. -/
theorem rescan_slot (N : Rows) (pick : Pick) (t : Shore) (h : ℕ) (xs : List ℕ) :
    (merge N pick t h xs).level (h+1) = empty :=
  merge_end _ _ _ _ _ (Nat.lt_succ_self _)

theorem tree_end (N : Rows) (pick : Pick) (h d : ℕ) (xs : List ℕ) (i j : ℕ)
    (hout : d ≤ i ∨ h+2 ≤ j) : (tree N pick h d xs).data i j = empty := by
  induction d generalizing xs i with
  | zero => rfl
  | succ d ih =>
    rw [tree]
    split
    · rfl
    · cases i with
      | zero =>
        have he (ys zs : List ℕ) :
            column N h (span zs) (merge N pick (span zs) h ys) j = empty := by
          rw [column, ite_eq_right (by omega)]
          exact merge_end _ _ _ _ _ (by omega)
        simp only [splitGrid, he]
        rfl
      | succ i =>
        change join ((tree N pick h d (left xs)).data i j)
          ((tree N pick h d (right xs)).data i j) = empty
        rw [ih _ i (by omega), ih _ i (by omega)]
        rfl

end DyadicRank.StoredBit.FastLoop
