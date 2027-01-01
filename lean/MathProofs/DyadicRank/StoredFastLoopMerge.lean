import MathProofs.DyadicRank.StoredFastLoopLevel

/-! Postorder selection on a source interval. The two child outputs
become the next pool. No rank is supplied to the procedure. -/
namespace DyadicRank.StoredBit.FastLoop

structure Run where
  chosen : List ℕ
  peak : ℕ
  level : ℕ → Level

def issue (N : Rows) (pick : Pick) (t : Shore) (pool : List ℕ)
    (peak : ℕ) (children : ℕ → Level) : Run :=
  let b := inspect N t pool.length pool 0
  let kept := pick t pool b.keys
  ⟨kept, max kept.length peak, fun
    | 0 => one pool.length b
    | j+1 => children j⟩

def leaf (N : Rows) (pick : Pick) (t : Shore) (xs : List ℕ) :=
  issue N pick t xs 0 (fun _ => empty)

def combine (N : Rows) (pick : Pick) (t : Shore) (u v : Run) :=
  issue N pick t (u.chosen ++ v.chosen) (max u.peak v.peak) (fun j => join (u.level j) (v.level j))

def left (xs : List ℕ) := xs.take (xs.length / 2)
def right (xs : List ℕ) := xs.drop (xs.length / 2)

theorem halves (xs : List ℕ) : left xs ++ right xs = xs := List.take_append_drop ..

theorem half_size {xs : List ℕ} {d : ℕ} (h : 2 ≤ xs.length) (hd : xs.length ≤ 2^(d+1)) :
    0 < (left xs).length ∧ (left xs).length ≤ 2^d ∧
    0 < (right xs).length ∧ (right xs).length ≤ 2^d := by
  rw [pow_succ] at hd
  simp only [left, right, List.length_take, List.length_drop]
  omega

def merge (N : Rows) (pick : Pick) (t : Shore) : ℕ → List ℕ → Run
  | 0, xs => leaf N pick t xs
  | d+1, xs =>
    if xs.length < 2 then leaf N pick t xs else
      combine N pick t (merge N pick t d (left xs)) (merge N pick t d (right xs))

structure Good (r : ℕ) (N : Rows) (xs : List ℕ) (u : Run) : Prop where
  pool : smaller N u.chosen xs
  width : u.chosen.length ≤ r
  bounds : ∀ j, Bounds r N xs (u.level j)

variable {r d : ℕ} {N : Rows} {pick : Pick} {t : Shore} {xs ys : List ℕ} {u v : Run}

theorem issue_good (h : selects pick) (hx : 0 < xs.length)
    (hm : smaller N ys xs) (hw : ys.length ≤ 2*r) {p : ℕ} {f : ℕ → Level}
    (hf : ∀ j, Bounds r N xs (f j)) (hp : (issue N pick t ys p f).peak ≤ r) :
    Good r N xs (issue N pick t ys p f) := by
  have hs := h.smaller_pool N t ys (inspect N t ys.length ys 0).keys
  refine ⟨⟨hs.1.trans hm.1, hs.2.trans hm.2⟩, (max_le_iff.mp hp).1, ?_⟩
  intro j
  cases j with
  | zero => exact one_bounds t hx hm hw
  | succ j => exact hf j

theorem leaf_good (h : selects pick) (hr : 1 ≤ r) (hx : 0 < xs.length) (hl : xs.length ≤ 1)
    (hp : (leaf N pick t xs).peak ≤ r) : Good r N xs (leaf N pick t xs) :=
  issue_good h hx ⟨le_refl _,le_refl _⟩ (by omega) (fun _ => empty_bounds ..) hp

theorem merge_good (h : selects pick) (hr : 1 ≤ r) (hx : 0 < xs.length)
    (hd : xs.length ≤ 2^d) (hp : (merge N pick t d xs).peak ≤ r) :
    Good r N xs (merge N pick t d xs) := by
  induction d generalizing xs with
  | zero =>
    rw [merge] at hp ⊢
    exact leaf_good h hr hx hd hp
  | succ d ih =>
    rw [merge] at hp ⊢
    split
    · rename_i hl
      rw [ite_eq_left hl] at hp
      exact leaf_good h hr hx (by omega) hp
    · rename_i hl
      rw [ite_eq_right hl] at hp
      obtain ⟨hl₁,hl₂,hr₁,hr₂⟩ := half_size (by omega : 2 ≤ xs.length) hd
      have hpeak := max_le_iff.mp (max_le_iff.mp hp).2
      have a := ih hl₁ hl₂ hpeak.1
      have b := ih hr₁ hr₂ hpeak.2
      have hm := a.pool.join b.pool
      rw [halves] at hm
      refine issue_good h hx hm ?_ ?_ hp
      · rw [List.length_append]
        have := a.width
        have := b.width
        omega
      · intro j
        have hb := (a.bounds j).append (b.bounds j)
        rwa [halves] at hb

theorem merge_end (N : Rows) (pick : Pick) (t : Shore) (d : ℕ) (xs : List ℕ)
    {j : ℕ} (hj : d < j) : (merge N pick t d xs).level j = empty := by
  induction d generalizing j xs with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ d ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [merge]
      split
      · rfl
      · change join ((merge N pick t d (left xs)).level j)
          ((merge N pick t d (right xs)).level j) = empty
        rw [ih _ (by omega), ih _ (by omega)]
        rfl

end DyadicRank.StoredBit.FastLoop
