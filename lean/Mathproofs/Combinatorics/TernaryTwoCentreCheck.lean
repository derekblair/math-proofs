import Mathproofs.Combinatorics.TernaryTwoCentreReduction

/-!
# A kernel-checkable certificate format for the two-centre criterion

`no_cover_of_two_centre_bound` needs, for every profile `(x, a, b, c, d)` of the first
three centres, either the volume inequality or the two-centre inequality for every pair of
`abc` histograms. This file turns those requirements into Boolean checks that the kernel
can evaluate with `decide +kernel`.

* `evalThree` and `evalFour` run the packed evaluator of `TernaryPackedBox` over grouped
  columns, one column kind after another. `evalThree_mass` and `evalFour_mass` identify
  their residues with `outsideThree` and `outsideFour`.
* `minFour` is the smallest residue of `evalFour` over all histograms of the `abc` columns.
* `leafOK` checks one profile: the volume test, or else the two-centre test with the two
  minima. `checkRow n L β cap3 cap5 x a` checks every profile with leading multiplicities
  `x, a` (a *row*), and `checkCell` every profile with leading multiplicities `x, a, b`
  (a *cell*). A shard is a run of consecutive rows (`checkRows`), of consecutive cells in
  one row (`checkCells`) or of consecutive profiles in one cell (`checkLeaves`), so that
  each kernel check stays small.
* `LeavesUpTo`, `CellsUpTo`, `RowsUpTo` and `AllRows` collect the shards.
  `no_cover_of_rows` is the final criterion.

The bookkeeping follows `TernaryFourBallCheck`. Nothing here is specific to a dimension;
instances live in separate certificate modules.
-/

namespace TwoCentre
open TernaryCover HammingCover PackedBox H12Packed

/-! ## Packed evaluation of grouped columns -/

/-- `m` packed columns of one kind. -/
def prep (β : Nat) (cap : Vec 4) (k : QuadKind) : Nat → Nat → Nat
  | 0, x => x
  | m+1, x => prep β cap k m (pstep β cap (stepQ k .a) (stepQ k .b) (stepQ k .c) x)

theorem prun_replicate_append (β : Nat) (cap : Vec 4) (k : QuadKind) (rest : List QuadKind)
    (m : Nat) : ∀ x, prun β cap stepQ (List.replicate m k ++ rest) x =
      prun β cap stepQ rest (prep β cap k m x) := by
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    rw [List.replicate_succ, List.cons_append]
    exact ih (pstep β cap (stepQ k .a) (stepQ k .b) (stepQ k .c) x)

theorem prun_replicate (β : Nat) (cap : Vec 4) (k : QuadKind) (m x : Nat) :
    prun β cap stepQ (List.replicate m k) x = prep β cap k m x := by
  have h := prun_replicate_append β cap k [] m x
  rw [List.append_nil] at h
  exact h

/-- Packed count of the words outside the first three balls, for the profile
`(x, a, b, c, d)`. The multiplicities are separate arguments, so profiles with a common
prefix share their partial runs in the kernel's cache. -/
def evalThree (β : Nat) (cap : Vec 4) (x a b c d : Nat) : Nat :=
  prep β cap (.abc, .a) d (prep β cap (.abb, .a) c (prep β cap (.aba, .a) b
    (prep β cap (.aab, .a) a (prep β cap (.aaa, .a) x 1))))

/-- Packed count for the refined columns of the profile `(x, a, b, c, ·)` when the further
centre has histogram `(ha, hb, hc)` on the `abc` columns. -/
def evalFour (β : Nat) (cap : Vec 4) (x a b c ha hb hc : Nat) : Nat :=
  prep β cap (.abc, .c) hc (prep β cap (.abc, .b) hb (prep β cap (.abc, .a) ha
    (prep β cap (.abb, .c) c (prep β cap (.aba, .c) b (prep β cap (.aab, .c) a
      (prep β cap (.aaa, .b) x 1))))))

theorem prun_three (β : Nat) (cap : Vec 4) (x a b c d : Nat) :
    prun β cap stepQ ((groupedKinds (x, a, b, c, d)).map fun k => (k, .a)) 1 =
      evalThree β cap x a b c d := by
  simp only [groupedKinds, List.map_append, List.map_replicate, List.append_assoc,
    prun_replicate_append, prun_replicate]
  rfl

theorem prun_four (β : Nat) (cap : Vec 4) (x a b c d ha hb hc : Nat) :
    prun β cap stepQ (blocks (x, a, b, c, d) (ha, hb, hc)) 1 =
      evalFour β cap x a b c ha hb hc := by
  simp only [blocks, quadBlock, List.append_assoc, prun_replicate_append, prun_replicate]
  rfl

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by
  cases b <;> decide

theorem bump_stepQ (k : QuadKind) (d : Digit) : Bump (stepQ k d) := by
  intro i
  exact Fin.cases (bit_le_one _) (fun i => Fin.cases (bit_le_one _) (fun i =>
    Fin.cases (bit_le_one _) (fun _ => bit_le_one _) i) i) i

theorem length_three (x a b c d : Nat) :
    ((groupedKinds (x, a, b, c, d)).map fun k => (k, Digit.a)).length = x + a + b + c + d := by
  simp only [groupedKinds, List.length_map, List.length_append, List.length_replicate]

theorem length_four (x a b c d ha hb hc : Nat) :
    (blocks (x, a, b, c, d) (ha, hb, hc)).length = x + a + b + c + (ha + hb + hc) := by
  simp only [blocks, quadBlock, List.length_append, List.length_replicate]

theorem nodup_of_check {cap : Vec 4} (h : increasing (boxIdx cap) = true) :
    (boxAddrs cap).Nodup := by
  rw [boxAddrs_eq_boxIdx]
  exact nodup_of_increasing _ h

/-- The residue of `evalThree` counts the words outside the first three balls. -/
theorem evalThree_mass {β n L : Nat} (hβ : 0 < β)
    (hnd : increasing (boxIdx (capsT n L 0)) = true) (h3 : 3^n < 2^β - 1)
    (x a b c d : Nat) (hp : x + a + b + c + d = n) :
    evalThree β (capsT n L 0) x a b c d % (2^β - 1) = outsideThree n L (x, a, b, c, d) := by
  rw [← prun_three]
  exact prun_mass hβ (nodup_of_check hnd) stepQ bump_stepQ _
    (by rw [length_three, hp]; exact h3)

/-- The residue of `evalFour` counts the refined columns outside four balls. -/
theorem evalFour_mass {β n L t : Nat} (hβ : 0 < β)
    (hnd : increasing (boxIdx (capsT n L t)) = true) (h3 : 3^n < 2^β - 1)
    (x a b c d ha hb hc : Nat) (hp : x + a + b + c + (ha + hb + hc) = n) :
    evalFour β (capsT n L t) x a b c ha hb hc % (2^β - 1) =
      outsideFour n L t (x, a, b, c, d) (ha, hb, hc) := by
  rw [← prun_four β _ x a b c d]
  exact prun_mass hβ (nodup_of_check hnd) stepQ bump_stepQ _
    (by rw [length_four, hp]; exact h3)

/-! ## Minima over the `abc` histograms -/

theorem sum_of_mem_splits {d : Nat} {h : Split} (hh : h ∈ splits d) :
    h.1 + h.2.1 + h.2.2 = d := by
  unfold splits at hh
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hh
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  simp only [List.mem_range] at hi hj
  show i + j + (d - i - j) = d
  omega

/-- The smallest residue of `evalFour` over the histograms of `d` columns. -/
def minFour (β : Nat) (cap : Vec 4) (x a b c d : Nat) : Nat :=
  (splits d).foldl (fun m h => min m (evalFour β cap x a b c h.1 h.2.1 h.2.2 % (2^β - 1)))
    (2^β)

theorem minFour_le {β n L t : Nat} (hβ : 0 < β)
    (hnd : increasing (boxIdx (capsT n L t)) = true) (h3 : 3^n < 2^β - 1)
    (x a b c d : Nat) (hp : x + a + b + c + d = n) (h : Split) (hh : h ∈ splits d) :
    minFour β (capsT n L t) x a b c d ≤ outsideFour n L t (x, a, b, c, d) h := by
  have hs := sum_of_mem_splits hh
  obtain ⟨ha, hb, hc⟩ := h
  rw [← evalFour_mass hβ hnd h3 x a b c d ha hb hc (by simp only at hs; omega)]
  exact H12PackedBridge.fold_min_le_member
    (fun h : Split => evalFour β (capsT n L t) x a b c h.1 h.2.1 h.2.2 % (2^β - 1))
    (splits d) (2^β) (ha, hb, hc) hh

/-! ## Boolean checks -/

/-- The profile `(x, a, b, c, n-x-a-b-c)` passes the volume test or the two-centre test. -/
def leafOK (n L β cap3 cap5 x a b c : Nat) : Bool :=
  let d := n - x - a - b - c
  let u := evalThree β (capsT n L 0) x a b c d % (2^β - 1)
  decide (cap3 < u) ||
    decide (u + cap5 < minFour β (capsT n L 3) x a b c d + minFour β (capsT n L 4) x a b c d)

/-- Every profile with leading multiplicities `x, a, b` (a *cell*). -/
def checkCell (n L β cap3 cap5 x a b : Nat) : Bool :=
  (List.range (n - x - a - b + 1)).all fun c => leafOK n L β cap3 cap5 x a b c

/-- Every profile with leading multiplicities `x, a` (a *row*). -/
def checkRow (n L β cap3 cap5 x a : Nat) : Bool :=
  (List.range (n - x - a + 1)).all fun b => checkCell n L β cap3 cap5 x a b

/-- The profiles `c, c+1, …, c+k-1` of cell `(x, a, b)`. -/
def checkLeaves (n L β cap3 cap5 x a b c k : Nat) : Bool :=
  (List.range k).all fun j => leafOK n L β cap3 cap5 x a b (c + j)

/-- The cells `b, b+1, …, b+k-1` of row `(x, a)`. -/
def checkCells (n L β cap3 cap5 x a b k : Nat) : Bool :=
  (List.range k).all fun j => checkCell n L β cap3 cap5 x a (b + j)

/-- The rows `a, a+1, …, a+k-1` with leading multiplicity `x`. -/
def checkRows (n L β cap3 cap5 x a k : Nat) : Bool :=
  (List.range k).all fun j => checkRow n L β cap3 cap5 x (a + j)

theorem leafOK_sound {n L β cap3 cap5 : Nat} (hβ : 0 < β)
    (hnd0 : increasing (boxIdx (capsT n L 0)) = true)
    (hnd3 : increasing (boxIdx (capsT n L 3)) = true)
    (hnd4 : increasing (boxIdx (capsT n L 4)) = true) (h3 : 3^n < 2^β - 1)
    (hcap3 : (ballSlice n 0 (L-3)).sum ≤ cap3) (hcap5 : (ballSlice n 0 (L-5)).sum ≤ cap5)
    {x a b c d : Nat} (hp : x + a + b + c + d = n)
    (h : leafOK n L β cap3 cap5 x a b c = true) :
    (ballSlice n 0 (L-3)).sum < outsideThree n L (x, a, b, c, d) ∨
      ∀ hA ∈ splits d, ∀ hB ∈ splits d,
        outsideThree n L (x, a, b, c, d) + (ballSlice n 0 (L-5)).sum <
          outsideFour n L 3 (x, a, b, c, d) hA + outsideFour n L 4 (x, a, b, c, d) hB := by
  have hd : n - x - a - b - c = d := by omega
  have hU := evalThree_mass hβ hnd0 h3 x a b c d hp
  simp only [leafOK, hd, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [hU] at h
  rcases h with h | h
  · exact Or.inl (Nat.lt_of_le_of_lt hcap3 h)
  · refine Or.inr fun hA hAm hB hBm => ?_
    have e3 := minFour_le hβ hnd3 h3 x a b c d hp hA hAm
    have e4 := minFour_le hβ hnd4 h3 x a b c d hp hB hBm
    omega

theorem checkRow_sound {n L β cap3 cap5 x a : Nat}
    (h : checkRow n L β cap3 cap5 x a = true) (b c d : Nat)
    (hsum : x + a + b + c + d = n) : leafOK n L β cap3 cap5 x a b c = true := by
  simp only [checkRow, checkCell, List.all_eq_true, List.mem_range] at h
  exact h b (by omega) c (by omega)

/-! ## Collecting shards

A shard is a run of whole rows (`checkRows`), a run of cells inside one row
(`checkCells`), or a run of profiles inside one cell (`checkLeaves`). -/

/-- Profiles `0 ≤ c < m` of cell `(x, a, b)` are certified. -/
def LeavesUpTo (n L β cap3 cap5 x a b m : Nat) : Prop :=
  ∀ c < m, leafOK n L β cap3 cap5 x a b c = true

theorem leavesUpTo_zero (n L β cap3 cap5 x a b : Nat) : LeavesUpTo n L β cap3 cap5 x a b 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem leavesUpTo_shard {n L β cap3 cap5 x a b c k : Nat}
    (h : LeavesUpTo n L β cap3 cap5 x a b c)
    (hs : checkLeaves n L β cap3 cap5 x a b c k = true) :
    LeavesUpTo n L β cap3 cap5 x a b (c + k) := by
  intro c' hc'
  by_cases hlt : c' < c
  · exact h c' hlt
  · simp only [checkLeaves, List.all_eq_true, List.mem_range] at hs
    have e := hs (c' - c) (by omega)
    rw [show c + (c' - c) = c' by omega] at e
    exact e

theorem checkCell_of_leaves {n L β cap3 cap5 x a b : Nat}
    (h : LeavesUpTo n L β cap3 cap5 x a b (n - x - a - b + 1)) :
    checkCell n L β cap3 cap5 x a b = true := by
  simp only [checkCell, List.all_eq_true, List.mem_range]
  exact h

/-- Cells `0 ≤ b < m` of row `(x, a)` are certified. -/
def CellsUpTo (n L β cap3 cap5 x a m : Nat) : Prop :=
  ∀ b < m, checkCell n L β cap3 cap5 x a b = true

theorem cellsUpTo_zero (n L β cap3 cap5 x a : Nat) : CellsUpTo n L β cap3 cap5 x a 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem cellsUpTo_shard {n L β cap3 cap5 x a b k : Nat}
    (h : CellsUpTo n L β cap3 cap5 x a b)
    (hs : checkCells n L β cap3 cap5 x a b k = true) :
    CellsUpTo n L β cap3 cap5 x a (b + k) := by
  intro b' hb'
  by_cases hlt : b' < b
  · exact h b' hlt
  · simp only [checkCells, List.all_eq_true, List.mem_range] at hs
    have e := hs (b' - b) (by omega)
    rw [show b + (b' - b) = b' by omega] at e
    exact e

theorem cellsUpTo_succ {n L β cap3 cap5 x a b : Nat} (h : CellsUpTo n L β cap3 cap5 x a b)
    (hb : checkCell n L β cap3 cap5 x a b = true) : CellsUpTo n L β cap3 cap5 x a (b + 1) := by
  intro b' hb'
  by_cases hlt : b' < b
  · exact h b' hlt
  · rw [show b' = b by omega]
    exact hb

theorem checkRow_of_cells {n L β cap3 cap5 x a : Nat}
    (h : CellsUpTo n L β cap3 cap5 x a (n - x - a + 1)) :
    checkRow n L β cap3 cap5 x a = true := by
  simp only [checkRow, List.all_eq_true, List.mem_range]
  exact h

/-- Rows `0 ≤ a < m` with leading multiplicity `x` are certified. -/
def RowsUpTo (n L β cap3 cap5 x m : Nat) : Prop :=
  ∀ a < m, checkRow n L β cap3 cap5 x a = true

theorem rowsUpTo_zero (n L β cap3 cap5 x : Nat) : RowsUpTo n L β cap3 cap5 x 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem rowsUpTo_shard {n L β cap3 cap5 x a k : Nat} (h : RowsUpTo n L β cap3 cap5 x a)
    (hs : checkRows n L β cap3 cap5 x a k = true) : RowsUpTo n L β cap3 cap5 x (a + k) := by
  intro a' ha'
  by_cases hlt : a' < a
  · exact h a' hlt
  · simp only [checkRows, List.all_eq_true, List.mem_range] at hs
    have e := hs (a' - a) (by omega)
    rw [show a + (a' - a) = a' by omega] at e
    exact e

theorem rowsUpTo_succ {n L β cap3 cap5 x a : Nat} (h : RowsUpTo n L β cap3 cap5 x a)
    (ha : checkRow n L β cap3 cap5 x a = true) : RowsUpTo n L β cap3 cap5 x (a + 1) := by
  intro a' ha'
  by_cases hlt : a' < a
  · exact h a' hlt
  · rw [show a' = a by omega]
    exact ha

/-- Leading multiplicities `0 ≤ x < m` are certified. -/
def AllRows (n L β cap3 cap5 m : Nat) : Prop :=
  ∀ x < m, RowsUpTo n L β cap3 cap5 x (n - x + 1)

theorem allRows_zero (n L β cap3 cap5 : Nat) : AllRows n L β cap3 cap5 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem allRows_succ {n L β cap3 cap5 m : Nat} (h : AllRows n L β cap3 cap5 m)
    (hm : RowsUpTo n L β cap3 cap5 m (n - m + 1)) : AllRows n L β cap3 cap5 (m + 1) := by
  intro x hx
  by_cases hlt : x < m
  · exact h x hlt
  · rw [show x = m by omega]
    exact hm

/-! ## The criterion -/

/-- **Certified two-centre criterion.** -/
theorem no_cover_of_rows {n L β cap3 cap5 : Nat} (hL : 5 ≤ L) (hLn : L ≤ n) (hβ : 0 < β)
    (hnd0 : increasing (boxIdx (capsT n L 0)) = true)
    (hnd3 : increasing (boxIdx (capsT n L 3)) = true)
    (hnd4 : increasing (boxIdx (capsT n L 4)) = true) (h3 : 3^n < 2^β - 1)
    (hcap3 : (ballSlice n 0 (L-3)).sum ≤ cap3) (hcap5 : (ballSlice n 0 (L-5)).sum ≤ cap5)
    (hrows : AllRows n L β cap3 cap5 (n + 1)) :
    ¬ HasHammingBurningCover n L := by
  apply no_cover_of_two_centre_bound n L hL hLn
  intro x a b c d hp
  exact leafOK_sound hβ hnd0 hnd3 hnd4 h3 hcap3 hcap5 hp
    (checkRow_sound (hrows x (by omega) a (by omega)) b c d hp)

end TwoCentre

#print axioms TwoCentre.evalThree_mass
#print axioms TwoCentre.evalFour_mass
#print axioms TwoCentre.no_cover_of_rows
