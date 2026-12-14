import Mathproofs.Combinatorics.TernaryTokushigeProduct

/-!
# Tokushige's problem: product sets over coalesced blocks

`TokushigeProduct` counts a product set whose blocks are the nine column types of the first
three centres. Here types are coalesced: a labelling `β : Fin 9 → Fin 9` sends every type to a
block, and the product set prescribes the symbol counts `m b` of a word on the columns of each
block `b`.

On a block that contains columns of several types the agreements with the first three centres
are no longer constant on the product set; they are bounded instead.

* `agree_bounds`: two words of the same length `p` with symbol counts `h` and `m` agree in at
  least `Σ_c (h_c + m_c - p)` (truncated subtraction) and at most `Σ_c min(h_c, m_c)` places.
* `esub_blockCols_counts`: if a further word reads `s t` on the columns of type `t`, its symbol
  counts on block `b` are sums of type counts (`blockHist`).
* `bal`, `balVec`: the balanced symbol counts of a block of size `p` with phase `φ`.
* `FirstBands`: the bounds of the first three centres, summed over the blocks, lie in their bands.
* `agree_blocks`, `first_three_blocks`: if these bounds put the agreements with the first three
  centres into their bands, every word of the coalesced product set is good for them.
* `exists_good_word_blocks`: the union bound of `TokushigeProduct.exists_good_word_of` over the
  coalesced product set.

With `β = id` the bounds are exact and this is the product set of `TokushigeProduct`.
-/

namespace TokushigeBlocks
open TernaryCover TernaryContingency TernaryNumericRows PackedConv BlockDist BlockProduct
open PackedWindows TokushigeProblem TokushigeProduct OneCenterBudget

/-! ## Agreements of two words with given symbol counts -/

/-- The least number of agreements of two words of length `p` with symbol counts `h`, `m`. -/
def lo3 (h m : ColorCounts) (p : Nat) : Nat :=
  (h.1 + m.1 - p) + (h.2.1 + m.2.1 - p) + (h.2.2 + m.2.2 - p)

/-- The largest number of agreements of two words with symbol counts `h`, `m`. -/
def hi3 (h m : ColorCounts) : Nat :=
  min h.1 m.1 + min h.2.1 m.2.1 + min h.2.2 m.2.2

theorem tally_rows (x y : Word) (hxy : x.length = y.length) (s : Digit) :
    tally s x = table x y s .a + table x y s .b + table x y s .c := by
  have h1 := row_length s x y hxy
  have h2 := wordCounts_total (row s x y)
  simp only [wordCounts] at h2
  unfold table
  omega

/-- **Agreements of two words with given symbol counts.** -/
theorem agree_bounds (x y : Word) (hxy : x.length = y.length) :
    lo3 (wordCounts x) (wordCounts y) x.length ≤ agreeW x y ∧
      agreeW x y ≤ hi3 (wordCounts x) (wordCounts y) := by
  rw [agreeW_table x y]
  have ca := tested_color_marginal x y .a hxy
  have cb := tested_color_marginal x y .b hxy
  have cc := tested_color_marginal x y .c hxy
  have ra := tally_rows x y hxy .a
  have rb := tally_rows x y hxy .b
  have rc := tally_rows x y hxy .c
  have tx := wordCounts_total x
  simp only [wordCounts] at tx
  simp only [lo3, hi3, wordCounts]
  omega

/-! ## Sums over the nine types -/

/-- `Σ_t f t` over the nine types. -/
def sum9 (f : Fin 9 → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

theorem sum9_eq_map (f : Fin 9 → Nat) : ((List.finRange 9).map f).sum = sum9 f := by
  simp [sum9, List.finRange_succ, List.sum_cons]
  omega

theorem sum9_add (f g : Fin 9 → Nat) : sum9 (fun t => f t + g t) = sum9 f + sum9 g := by
  simp only [sum9]
  omega

theorem sum9_congr {f g : Fin 9 → Nat} (h : ∀ t, f t = g t) : sum9 f = sum9 g := by
  simp only [sum9, h]

theorem sum9_le {f g : Fin 9 → Nat} (h : ∀ t, f t ≤ g t) : sum9 f ≤ sum9 g := by
  simp only [sum9]
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7; have := h 8
  omega

theorem sum9_single (t₀ : Fin 9) (g : Fin 9 → Nat) :
    sum9 (fun t => if t₀ = t then g t else 0) = g t₀ := by
  rcases t₀ with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | i, hi⟩
  all_goals first
    | (simp [sum9]; done)
    | (exfalso; omega)

theorem sum9_ite_zero (P : Fin 9 → Prop) [DecidablePred P] :
    sum9 (fun t => if P t then 0 else 0) = 0 := by
  simp [sum9]

/-! ## Block columns -/

/-- Labelled columns relabelled by the blocks of `β`. -/
def blockCols (β : Fin 9 → Fin 9) (cs : List (Fin 9 × Digit)) : List (Fin 9 × Digit) :=
  cs.map fun q => (β q.1, q.2)

/-- The number of columns of block `b`, for type counts `n`. -/
def blockSize (n : Fin 9 → Nat) (β : Fin 9 → Fin 9) (b : Fin 9) : Nat :=
  sum9 fun t => if β t = b then n t else 0

/-- The symbol counts on block `b` of a further word that reads `s t` on the columns of type
`t`, for type counts `n`. -/
def blockHist (n : Fin 9 → Nat) (β : Fin 9 → Fin 9) (s : Fin 9 → Digit) (b : Fin 9) :
    ColorCounts :=
  (sum9 fun t => if β t = b ∧ s t = .a then n t else 0,
   sum9 fun t => if β t = b ∧ s t = .b then n t else 0,
   sum9 fun t => if β t = b ∧ s t = .c then n t else 0)

theorem blockHist_total (n : Fin 9 → Nat) (β : Fin 9 → Fin 9) (s : Fin 9 → Digit) (b : Fin 9) :
    (blockHist n β s b).1 + (blockHist n β s b).2.1 + (blockHist n β s b).2.2 =
      blockSize n β b := by
  simp only [blockHist, blockSize, ← sum9_add]
  apply sum9_congr
  intro t
  by_cases hb : β t = b <;> cases s t <;> simp [hb]

theorem sum9_ite_succ (P : Fin 9 → Prop) [DecidablePred P] (f : Fin 9 → Nat) (t₀ : Fin 9) :
    sum9 (fun t => if P t then f t + (if (t₀ == t) = true then 1 else 0) else 0) =
      sum9 (fun t => if P t then f t else 0) + (if P t₀ then 1 else 0) := by
  have e : ∀ t, (if P t then f t + (if (t₀ == t) = true then 1 else 0) else 0) =
      (if P t then f t else 0) + (if t₀ = t then (if P t then 1 else 0) else 0) := by
    intro t
    by_cases hp : P t <;> by_cases ht : t₀ = t <;> simp [hp, ht]
  rw [sum9_congr e, sum9_add, sum9_single]

theorem wordCounts_cons (x : Digit) (w : Word) :
    wordCounts (x :: w) =
      ((wordCounts w).1 + (if x = .a then 1 else 0), (wordCounts w).2.1 + (if x = .b then 1 else 0),
        (wordCounts w).2.2 + (if x = .c then 1 else 0)) := by
  cases x <;> simp [wordCounts, tally, count, bit, Nat.add_comm]

/-- **Symbol counts on a block.** If a further word reads `s t` on the columns of type `t`,
its symbol counts on block `b` are the sums of the type counts of `b` by symbol. -/
theorem esub_blockCols_counts (β : Fin 9 → Fin 9) (s : Fin 9 → Digit) (b : Fin 9) :
    ∀ cs : List (Fin 9 × Digit), (∀ q ∈ cs, q.2 = s q.1) →
      wordCounts (esub b (blockCols β cs)) =
        blockHist (fun t => (cs.map Prod.fst).count t) β s b
  | [], _ => by
    simp only [blockCols, List.map_nil, esub, List.count_nil, blockHist, sum9_ite_zero]
    rfl
  | (t₀, x) :: cs, h => by
    have ih := esub_blockCols_counts β s b cs (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hx : x = s t₀ := h (t₀, x) List.mem_cons_self
    subst hx
    simp only [blockCols, List.map_cons] at ih ⊢
    simp only [List.count_cons, blockHist]
    rw [sum9_ite_succ, sum9_ite_succ, sum9_ite_succ]
    by_cases hb : β t₀ = b
    · rw [esub_eq _ _ hb, wordCounts_cons, ih]
      simp only [blockHist, hb, true_and]
    · rw [esub_ne _ _ hb, ih]
      simp only [blockHist, hb, false_and, ite_false, Nat.add_zero]

/-! ## The first three centres on a coalesced product set -/

theorem sum_finRange_le {f g : Fin 9 → Nat} (h : ∀ t, f t ≤ g t) :
    ((List.finRange 9).map f).sum ≤ ((List.finRange 9).map g).sum := by
  rw [sum9_eq_map, sum9_eq_map]
  exact sum9_le h

theorem blockCols_fst (β : Fin 9 → Fin 9) (v2 v3 e : Word) (h1 : v2.length = v3.length)
    (h2 : v2.length = e.length) :
    (blockCols β (cols v2 v3 e)).map Prod.fst = (typesOf v2 v3).map β := by
  rw [← cols_fst v2 v3 e h1 h2, List.map_map]
  simp only [blockCols, List.map_map]
  rfl

theorem blockCols_snd (β : Fin 9 → Fin 9) (v2 v3 e : Word) (h1 : v2.length = v3.length)
    (h2 : v2.length = e.length) :
    (blockCols β (cols v2 v3 e)).map Prod.snd = e := by
  have e1 : (blockCols β (cols v2 v3 e)).map Prod.snd = (cols v2 v3 e).map Prod.snd := by
    simp only [blockCols, List.map_map]
    rfl
  rw [e1, cols_snd v2 v3 e h1 h2]

theorem blockCols_length (β : Fin 9 → Fin 9) (v2 v3 e : Word) (h1 : v2.length = v3.length)
    (h2 : v2.length = e.length) : (blockCols β (cols v2 v3 e)).length = v2.length := by
  simp only [blockCols, List.length_map, cols_length v2 v3 e h1 h2]

/-- **Agreements with a further word constant on types**, over a coalesced product set: they
lie between the sums over the blocks of the bounds of `agree_bounds`. -/
theorem agree_blocks (β : Fin 9 → Fin 9) (m : Fin 9 → ColorCounts) (v2 v3 : Word)
    (h1 : v2.length = v3.length) (s : Fin 9 → Digit) (g : Digit → Digit → Digit)
    (hg : ∀ y z, g y z = s (typeOf y z)) (w : Word) (hw : w.length = v2.length)
    (hS : inS ((typesOf v2 v3).map β) m w = true) :
    sum9 (fun b => lo3 (blockHist (fun t => (typesOf v2 v3).count t) β s b) (m b)
        (blockSize (fun t => (typesOf v2 v3).count t) β b)) ≤ agreeW (List.zipWith g v2 v3) w ∧
      agreeW (List.zipWith g v2 v3) w ≤
        sum9 (fun b => hi3 (blockHist (fun t => (typesOf v2 v3).count t) β s b) (m b)) := by
  have he : v2.length = (List.zipWith g v2 v3).length := by simp [List.length_zipWith, h1]
  obtain ⟨e, rfl⟩ : ∃ e, e = List.zipWith g v2 v3 := ⟨_, rfl⟩
  let cs := cols v2 v3 (List.zipWith g v2 v3)
  let bc := blockCols β cs
  have hfst : bc.map Prod.fst = (typesOf v2 v3).map β := blockCols_fst β v2 v3 _ h1 he
  have hsnd : bc.map Prod.snd = List.zipWith g v2 v3 := blockCols_snd β v2 v3 _ h1 he
  have hlen : bc.length = w.length := by
    rw [blockCols_length β v2 v3 _ h1 he, hw]
  have hconst : ∀ q ∈ cs, q.2 = s q.1 := cols_const s g hg v2 v3
  have hcount : (fun t => (cs.map Prod.fst).count t) = fun t => (typesOf v2 v3).count t := by
    simp only [cs, cols_fst v2 v3 _ h1 he]
  rw [← hsnd, agree_kinds (List.finRange 9) nodup_finRange9 bc
    (fun c _ => List.mem_finRange c.1) w]
  -- each block
  have hblock : ∀ b : Fin 9,
      lo3 (blockHist (fun t => (typesOf v2 v3).count t) β s b) (m b)
          (blockSize (fun t => (typesOf v2 v3).count t) β b) ≤
        agreeW (esub b bc) (selectT (kindMask b bc) w) ∧
      agreeW (esub b bc) (selectT (kindMask b bc) w) ≤
        hi3 (blockHist (fun t => (typesOf v2 v3).count t) β s b) (m b) := by
    intro b
    have hx : wordCounts (esub b bc) = blockHist (fun t => (typesOf v2 v3).count t) β s b := by
      rw [esub_blockCols_counts β s b cs hconst, hcount]
    have hy : wordCounts (selectT (kindMask b bc) w) = m b := by
      have hm := List.all_eq_true.mp hS b (List.mem_finRange b)
      simp only [decide_eq_true_eq] at hm
      rw [kindMask_map, hfst]
      exact hm
    have hl : (esub b bc).length = (selectT (kindMask b bc) w).length := by
      rw [selectT_length _ w (by rw [kindMask_length, hlen]), nTrue_kindMask]
    have hsize : (esub b bc).length = blockSize (fun t => (typesOf v2 v3).count t) β b := by
      rw [← wordCounts_total (esub b bc), hx, blockHist_total]
    have hb := agree_bounds (esub b bc) (selectT (kindMask b bc) w) hl
    rw [hx, hy, hsize] at hb
    exact hb
  constructor
  · rw [← sum9_eq_map]
    exact sum_finRange_le fun b => (hblock b).1
  · rw [← sum9_eq_map]
    exact sum_finRange_le fun b => (hblock b).2

/-- The letter of `v₁` (`j = 1`) or `v₂` (`j = 2`) on columns of type `t`; `0` for `j = 0`. -/
def typeLetter (j : Nat) (t : Fin 9) : Nat :=
  if j = 1 then t.val / 3 else if j = 2 then t.val % 3 else 0

/-- The letter of `shiftWord d vⱼ` on columns of type `t`. -/
def shiftLetter (j : Nat) (d : Digit) (t : Fin 9) : Digit := addDigit (ofCode (typeLetter j t)) d

/-- The count of symbol `c` in the balanced block of size `p` with phase `φ`: `p / 3`, plus one
for the `p % 3` symbols `φ, φ + 1, …` (mod 3). -/
def bal (p φ c : Nat) : Nat := p / 3 + if (c + 3 - φ % 3) % 3 < p % 3 then 1 else 0

/-- The balanced symbol counts of size `p` with phase `φ`. -/
def balVec (p φ : Nat) : ColorCounts := (bal p φ 0, bal p φ 1, bal p φ 2)

theorem bal_sum (p φ : Nat) : bal p φ 0 + bal p φ 1 + bal p φ 2 = p := by
  have hp : p % 3 < 3 := Nat.mod_lt _ (by decide)
  have hφ : φ % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold bal
  rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h <;>
    rcases (show φ % 3 = 0 ∨ φ % 3 = 1 ∨ φ % 3 = 2 by omega) with g | g | g <;>
    simp [h, g] <;> omega

/-- **The band conditions of a coalesced product set** for the first three centres, in terms of
the type counts `n`, the blocks `β` and the block symbol counts `m`. -/
def FirstBands (k : Nat) (n : Fin 9 → Nat) (β : Fin 9 → Fin 9) (m : Fin 9 → ColorCounts) : Prop :=
  ∀ j, j < 3 → ∀ d : Digit,
    k + 1 ≤ sum9 (fun b => lo3 (blockHist n β (shiftLetter j d) b) (m b) (blockSize n β b)) +
        (j + 1) ∧
      sum9 (fun b => hi3 (blockHist n β (shiftLetter j d) b) (m b)) ≤ k + (j + 1)

theorem addDigit_a_left (d : Digit) : addDigit .a d = d := by cases d <;> rfl

/-- **The first three centres** are good for every word of a coalesced product set whose bands
hold. -/
theorem first_three_blocks (k : Nat) (ctr : Nat → Word) (hl : ∀ j, (ctr j).length = 3 * k + 1)
    (β : Fin 9 → Fin 9) (m : Fin 9 → ColorCounts)
    (hband : FirstBands k (profile (ctr 0) (ctr 1) (ctr 2)) β m)
    (w : Word) (hw : w.length = 3 * k + 1)
    (hS : inS ((typesOf (vOf ctr 1) (vOf ctr 2)).map β) m w = true)
    (j : Nat) (hj3 : j < 3) (d : Digit) :
    goodColor k (j + 1) (agreeW (shiftWord d (vOf ctr j)) w) = true := by
  have hv : ∀ j, (vOf ctr j).length = 3 * k + 1 := fun j =>
    (differences_length _ _ ((hl 0).trans (hl j).symm)).trans (hl 0)
  let v2 := vOf ctr 1
  let v3 := vOf ctr 2
  have h1 : v2.length = v3.length := (hv 1).trans (hv 2).symm
  have hwl : w.length = v2.length := hw.trans (hv 1).symm
  have hn : profile (ctr 0) (ctr 1) (ctr 2) = fun t => (typesOf v2 v3).count t := rfl
  have hgood : ∀ (g : Digit → Digit → Digit),
      (∀ y z, g y z = shiftLetter j d (typeOf y z)) →
      shiftWord d (vOf ctr j) = List.zipWith g v2 v3 →
      goodColor k (j + 1) (agreeW (shiftWord d (vOf ctr j)) w) = true := by
    intro g hg hword
    have hb := agree_blocks β m v2 v3 h1 (shiftLetter j d) g hg w hwl hS
    have hjb := hband j hj3 d
    rw [hn] at hjb
    rw [hword]
    unfold goodColor
    simp only [decide_eq_true_eq]
    omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · refine hgood (fun _ _ => d) (fun y z => ?_) ?_
    · simp [shiftLetter, typeLetter, ofCode, addDigit_a_left]
    · show shiftWord d (vOf ctr 0) = _
      rw [zipWith_const d v2 v3 h1, hv 1]
      simp only [vOf, differences_self, hl 0, shiftWord, List.map_replicate]
      cases d <;> rfl
  · refine hgood (fun y _ => addDigit y d) (fun y z => ?_) ?_
    · simp only [shiftLetter, typeLetter, ite_true]
      rw [ofCode_typeOf_div]
    · rw [zipWith_left (fun y => addDigit y d) v2 v3 h1]
      rfl
  · refine hgood (fun _ z => addDigit z d) (fun y z => ?_) ?_
    · simp only [shiftLetter, typeLetter, show (2 : Nat) ≠ 1 by decide, ite_false, ite_true]
      rw [ofCode_typeOf_mod]
    · rw [zipWith_right (fun z => addDigit z d) v2 v3 h1]
      rfl

/-! ## Existence by counting over a coalesced product set -/

/-- **Existence by counting over a coalesced product set.** Let the bands of the first three
centres hold for the blocks `β` and block symbol counts `m`, and let the bad counts of the
centres `i = r + 4` (`r < bounds.length`, `2k ≤ bounds.length + 3`) be bounded by `bounds`.
If `3 · Σ bounds` is below the size of the product set, some word is good for every centre. -/
theorem exists_good_word_blocks (k : Nat) (ctr : Nat → Word)
    (hl : ∀ j, (ctr j).length = 3 * k + 1) (β : Fin 9 → Fin 9) (m : Fin 9 → ColorCounts)
    (hband : FirstBands k (profile (ctr 0) (ctr 1) (ctr 2)) β m)
    (bounds : List Nat) (hlen : 2 * k ≤ bounds.length + 3)
    (hwin : ∀ r, r < bounds.length → ∀ d : Digit,
      winVal (k + 1 - (r + 4)) (k + (r + 4) + 1)
        (distCols m (blockCols β (cols (vOf ctr 1) (vOf ctr 2) (shiftWord d (vOf ctr (r + 3)))))) ≤
          bounds.getD r 0)
    (hsum : 3 * bounds.sum <
      (distCols m (blockCols β (cols (vOf ctr 1) (vOf ctr 2) (vOf ctr 1)))).sum) :
    ∃ w : Word, w.length = 3 * k + 1 ∧
      ∀ j, j < 3 * k + 1 → good k (j + 1) (wordCounts (differenceWord (ctr j) w)) = true := by
  have hv : ∀ j, (vOf ctr j).length = 3 * k + 1 := fun j =>
    (differences_length _ _ ((hl 0).trans (hl j).symm)).trans (hl 0)
  have h1 : (vOf ctr 1).length = (vOf ctr 2).length := (hv 1).trans (hv 2).symm
  refine exists_good_word_of k ctr hl (inS ((typesOf (vOf ctr 1) (vOf ctr 2)).map β) m)
    (first_three_blocks k ctr hl β m hband) bounds hlen (fun r hr d => ?_) ?_
  · have he : (vOf ctr 1).length = (shiftWord d (vOf ctr (r + 3))).length := by
      rw [shiftWord_length, hv, hv]
    have h := count_bad_cols k (r + 4) (blockCols β (cols (vOf ctr 1) (vOf ctr 2)
      (shiftWord d (vOf ctr (r + 3))))) m
    rw [blockCols_fst β _ _ _ h1 he, blockCols_snd β _ _ _ h1 he,
      blockCols_length β _ _ _ h1 he, hv] at h
    rw [h]
    exact hwin r hr d
  · have h := count_inS_cols (blockCols β (cols (vOf ctr 1) (vOf ctr 2) (vOf ctr 1))) m
    rw [blockCols_fst β _ _ _ h1 rfl, blockCols_length β _ _ _ h1 rfl, hv] at h
    rw [h]
    exact hsum

/-- The block distributions of a coalesced product set are those of the blocks: the symbol
counts of a further word on block `b` form a histogram of the block's size. -/
theorem wordCounts_esub_blocks_mem (β : Fin 9 → Fin 9) (v2 v3 e : Word)
    (h1 : v2.length = v3.length) (h2 : v2.length = e.length) (b : Fin 9) :
    wordCounts (esub b (blockCols β (cols v2 v3 e))) ∈
      simplex (blockSize (fun t => (typesOf v2 v3).count t) β b) := by
  rcases hwc : wordCounts (esub b (blockCols β (cols v2 v3 e))) with ⟨x, y, z⟩
  rw [mem_simplex]
  have ht := wordCounts_total (esub b (blockCols β (cols v2 v3 e)))
  rw [hwc] at ht
  simp only at ht
  rw [ht, esub_length_count, blockCols_fst β v2 v3 e h1 h2]
  -- the count of a label among the relabelled types
  have key : ∀ l : List (Fin 9), (l.map β).count b =
      sum9 (fun t => if β t = b then l.count t else 0) := by
    intro l
    induction l with
    | nil => simp [sum9]
    | cons t₀ l ih =>
      simp only [List.map_cons, List.count_cons, ih]
      have e1 : ∀ t, (if β t = b then l.count t + (if (t₀ == t) = true then 1 else 0) else 0) =
          (if β t = b then l.count t else 0) +
            (if t₀ = t then (if β t = b then 1 else 0) else 0) := by
        intro t
        by_cases hp : β t = b <;> by_cases ht : t₀ = t <;> simp [hp, ht]
      rw [sum9_congr e1, sum9_add, sum9_single]
      by_cases hb : β t₀ = b <;> simp [hb]
  rw [key]
  rfl

end TokushigeBlocks

#print axioms TokushigeBlocks.agree_bounds
#print axioms TokushigeBlocks.esub_blockCols_counts
#print axioms TokushigeBlocks.agree_blocks
#print axioms TokushigeBlocks.first_three_blocks
#print axioms TokushigeBlocks.exists_good_word_blocks
#print axioms TokushigeBlocks.wordCounts_esub_blocks_mem
