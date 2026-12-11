import Mathproofs.Combinatorics.TernaryTokushigeProblem
import Mathproofs.Combinatorics.TernaryInitialBands
import Mathproofs.Combinatorics.TernaryBlockProduct
import Mathproofs.Combinatorics.TernaryPackedWindows

/-!
# Tokushige's problem by counting a product set

Fix centres `u₀, u₁, …` of length `n = 3k+1` (indexed from `0`, so centre `j` carries
Tokushige's index `i = j + 1`). Put `vⱼ = uⱼ - u₀`. Column `x` has the *type*
`3·v₁[x] + v₂[x] ∈ {0, …, 8}`. A word `w` is written as `u₀ + w'`, and `w'` is chosen from a
*product set*: on the columns of each type `t`, the letters of `w'` have prescribed symbol
counts `m t`.

* `count_bad`: the number of words of the product set that are bad for centre `j` and
  symbol `d` is `winVal (k+1-i) (k+i+1) D`, where `D` (`distOf`) is the convolution over the
  nine types of the block distributions `distL (m t) hₜ` and `hₜ` are the symbol counts of
  `vⱼ + d` on the columns of type `t`.
* `agree_const`: if a further word is constant on every type, its number of agreements is
  the same for every word of the product set. So the histogram bands of
  `TernaryPhaseBridge.balanced_prefix_all_k` make every word of the product set good for the
  first three centres.
* `exists_good_word`: if the bad counts of the centres `i = 4, …, 2k` are bounded by
  `bounds` and `3 · Σ bounds` is below the size of the product set, some word is good for
  every centre. Centres `i ≥ 2k+1` are good for every word.
* `statement_witness`: the conclusion in the form of `TokushigeProblem.Statement`.

The bounds themselves come from kernel-checked certificates (`TernaryTokushige7`).
-/

namespace TokushigeProduct
open TernaryCover TernaryContingency PackedConv BlockDist BlockProduct PackedWindows
open TokushigeProblem OneCenterBudget

/-! ## Column types -/

/-- The digit with code `c`, for `c < 3`. -/
def ofCode : Nat → Digit
  | 0 => .a
  | 1 => .b
  | _ => .c

/-- The type of a column on which `v₁` reads `y` and `v₂` reads `z`. -/
def typeOf (y z : Digit) : Fin 9 :=
  ⟨3 * symCode y + symCode z, by cases y <;> cases z <;> decide⟩

theorem ofCode_typeOf_div (y z : Digit) : ofCode ((typeOf y z).val / 3) = y := by
  cases y <;> cases z <;> rfl

theorem ofCode_typeOf_mod (y z : Digit) : ofCode ((typeOf y z).val % 3) = z := by
  cases y <;> cases z <;> rfl

/-- The column types of two words. -/
def typesOf : Word → Word → List (Fin 9)
  | y :: ys, z :: zs => typeOf y z :: typesOf ys zs
  | _, _ => []

/-- The columns labelled by type, carrying the symbols of a further word `e`. -/
def cols : Word → Word → Word → List (Fin 9 × Digit)
  | y :: ys, z :: zs, x :: xs => (typeOf y z, x) :: cols ys zs xs
  | _, _, _ => []

theorem typesOf_length : ∀ (v2 v3 : Word), v2.length = v3.length →
    (typesOf v2 v3).length = v2.length
  | [], _, _ => by simp [typesOf]
  | _ :: _, [], h => by simp at h
  | _ :: ys, _ :: zs, h => by
    simp [typesOf, typesOf_length ys zs (by simpa using h)]

theorem cols_fst : ∀ (v2 v3 e : Word), v2.length = v3.length → v2.length = e.length →
    (cols v2 v3 e).map Prod.fst = typesOf v2 v3
  | [], _, _, _, _ => by simp [cols, typesOf]
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | _ :: ys, _ :: zs, _ :: xs, h1, h2 => by
    simp only [cols, typesOf, List.map_cons]
    rw [cols_fst ys zs xs (by simpa using h1) (by simpa using h2)]

theorem cols_snd : ∀ (v2 v3 e : Word), v2.length = v3.length → v2.length = e.length →
    (cols v2 v3 e).map Prod.snd = e
  | [], _, [], _, _ => by simp [cols]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | _ :: ys, _ :: zs, _ :: xs, h1, h2 => by
    simp only [cols, List.map_cons]
    rw [cols_snd ys zs xs (by simpa using h1) (by simpa using h2)]

theorem cols_length (v2 v3 e : Word) (h1 : v2.length = v3.length) (h2 : v2.length = e.length) :
    (cols v2 v3 e).length = v2.length := by
  rw [← List.length_map (f := Prod.fst), cols_fst v2 v3 e h1 h2, typesOf_length v2 v3 h1]

/-- A further word given columnwise by a function of the two type letters is constant on
every type, as soon as that function factors through the type. -/
theorem cols_const (s : Fin 9 → Digit) (g : Digit → Digit → Digit)
    (hg : ∀ y z, g y z = s (typeOf y z)) :
    ∀ (v2 v3 : Word), ∀ q ∈ cols v2 v3 (List.zipWith g v2 v3), q.2 = s q.1
  | [], _, q, hq => by simp [cols] at hq
  | _ :: _, [], q, hq => by simp [cols] at hq
  | y :: ys, z :: zs, q, hq => by
    simp only [List.zipWith, cols] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hg y z
    · exact cols_const s g hg ys zs q hq

theorem zipWith_left (f : Digit → Digit) : ∀ (v2 v3 : Word), v2.length = v3.length →
    List.zipWith (fun y _ => f y) v2 v3 = v2.map f
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | y :: ys, _ :: zs, h => by
    simp [List.zipWith, zipWith_left f ys zs (by simpa using h)]

theorem zipWith_right (f : Digit → Digit) : ∀ (v2 v3 : Word), v2.length = v3.length →
    List.zipWith (fun _ z => f z) v2 v3 = v3.map f
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: ys, z :: zs, h => by
    simp [List.zipWith, zipWith_right f ys zs (by simpa using h)]

theorem zipWith_const (d : Digit) : ∀ (v2 v3 : Word), v2.length = v3.length →
    List.zipWith (fun _ _ => d) v2 v3 = List.replicate v2.length d
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | _ :: ys, _ :: zs, h => by
    simp [List.zipWith, zipWith_const d ys zs (by simpa using h), List.replicate_succ]

/-! ## Symbol counts of a difference word are agreements -/

theorem diff_eq_iff (x y d : Digit) : decide (diff x y = d) = decide (addDigit x d = y) := by
  cases x <;> cases y <;> cases d <;> rfl

/-- `c_d(w - v) = #{x : w[x] = v[x] + d}`. -/
theorem tally_differenceWord (d : Digit) : ∀ (v w : Word), v.length = w.length →
    tally d (differenceWord v w) = agreeW (shiftWord d v) w
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have ih := tally_differenceWord d xs ys (by simpa using h)
    show bit (decide (diff x y = d)) + tally d (differenceWord xs ys) =
      bit (decide (addDigit x d = y)) + agreeW (shiftWord d xs) ys
    rw [diff_eq_iff, ih]

/-! ## The product set -/

/-- Words whose letters on the columns of each type `t` have the symbol counts `m t`. -/
def inS (tys : List (Fin 9)) (m : Fin 9 → ColorCounts) (w : Word) : Bool :=
  (List.finRange 9).all fun t =>
    decide (wordCounts (selectT (tys.map fun k => decide (k = t)) w) = m t)

/-- The agreement distribution of the product set over labelled columns `cs`: the
convolution over the nine labels of the block distributions. The labels of `cs` select the
blocks of the product set and its symbols form the further word. -/
def distCols (m : Fin 9 → ColorCounts) (cs : List (Fin 9 × Digit)) : List Nat :=
  convNest ((List.finRange 9).map fun t => distL (m t) (wordCounts (esub t cs)))

/-- The agreement distribution of the product set with a further word `e`: the convolution
over the nine types of the block distributions. -/
def distOf (v2 v3 : Word) (m : Fin 9 → ColorCounts) (e : Word) : List Nat :=
  distCols m (cols v2 v3 e)

theorem kindMask_cols (v2 v3 e : Word) (h1 : v2.length = v3.length) (h2 : v2.length = e.length)
    (t : Fin 9) : kindMask t (cols v2 v3 e) = (typesOf v2 v3).map fun k => decide (k = t) := by
  rw [kindMask_map, cols_fst v2 v3 e h1 h2]

theorem nodup_finRange9 : (List.finRange 9).Nodup := by decide

/-- Words of the product set over labelled columns `cs` with at least `thr` agreements with
the symbols of `cs`. -/
theorem count_ge_cols (cs : List (Fin 9 × Digit)) (m : Fin 9 → ColorCounts) (thr : Nat) :
    count (fun w => inS (cs.map Prod.fst) m w && decide (thr ≤ agreeW (cs.map Prod.snd) w))
      (words cs.length) = tail thr (distCols m cs) := by
  have h := count_inProduct (List.finRange 9) nodup_finRange9 cs
    (fun c _ => List.mem_finRange c.1) m thr
  rw [distCols, ← h]
  congr 1
  funext w
  simp only [inProduct, inS, kindMask_map]

/-- The size of the product set over labelled columns. -/
theorem count_inS_cols (cs : List (Fin 9 × Digit)) (m : Fin 9 → ColorCounts) :
    count (inS (cs.map Prod.fst) m) (words cs.length) = (distCols m cs).sum := by
  have h := count_ge_cols cs m 0
  simp only [Nat.zero_le, decide_true, Bool.and_true] at h
  rw [h, tail_zero]

/-- Words of the product set with at least `thr` agreements with `e`. -/
theorem count_ge (v2 v3 e : Word) (h1 : v2.length = v3.length) (h2 : v2.length = e.length)
    (m : Fin 9 → ColorCounts) (thr : Nat) :
    count (fun w => inS (typesOf v2 v3) m w && decide (thr ≤ agreeW e w)) (words v2.length) =
      tail thr (distOf v2 v3 m e) := by
  have h := count_ge_cols (cols v2 v3 e) m thr
  rw [cols_fst v2 v3 e h1 h2, cols_snd v2 v3 e h1 h2, cols_length v2 v3 e h1 h2] at h
  exact h

/-- The size of the product set. -/
theorem count_inS (v2 v3 e : Word) (h1 : v2.length = v3.length) (h2 : v2.length = e.length)
    (m : Fin 9 → ColorCounts) :
    count (inS (typesOf v2 v3) m) (words v2.length) = (distOf v2 v3 m e).sum := by
  have h := count_ge v2 v3 e h1 h2 m 0
  simp only [Nat.zero_le, decide_true, Bool.and_true] at h
  rw [h, tail_zero]

theorem count_window_split {α : Type} (P : α → Bool) (g : α → Nat) (a b : Nat) (hab : a ≤ b) :
    ∀ xs : List α,
      count (fun x => P x && !(decide (a ≤ g x) && !decide (b ≤ g x))) xs +
          count (fun x => P x && decide (a ≤ g x)) xs =
        count P xs + count (fun x => P x && decide (b ≤ g x)) xs := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e1 : ∀ q : α → Bool, count q (x :: xs) = bit (q x) + count q xs := fun _ => rfl
    simp only [e1]
    have key : bit (P x && !(decide (a ≤ g x) && !decide (b ≤ g x))) +
        bit (P x && decide (a ≤ g x)) = bit (P x) + bit (P x && decide (b ≤ g x)) := by
      rcases Bool.eq_false_or_eq_true (P x) with hp | hp <;>
        by_cases h1 : a ≤ g x <;> by_cases h2 : b ≤ g x <;> simp [hp, h1, h2, bit] <;> omega
    omega

theorem goodColor_eq (k i x : Nat) :
    goodColor k i x = (decide (k + 1 - i ≤ x) && !decide (k + i + 1 ≤ x)) := by
  unfold goodColor
  by_cases h1 : k + 1 - i ≤ x <;> by_cases h2 : k + i + 1 ≤ x <;> simp [h1, h2] <;> omega

/-- **Bad words are a window of the agreement distribution**, over labelled columns. -/
theorem count_bad_cols (k i : Nat) (cs : List (Fin 9 × Digit)) (m : Fin 9 → ColorCounts) :
    count (fun w => inS (cs.map Prod.fst) m w && !goodColor k i (agreeW (cs.map Prod.snd) w))
      (words cs.length) = winVal (k + 1 - i) (k + i + 1) (distCols m cs) := by
  have hs := count_window_split (inS (cs.map Prod.fst) m) (agreeW (cs.map Prod.snd)) (k + 1 - i)
    (k + i + 1) (by omega) (words cs.length)
  rw [count_ge_cols, count_ge_cols, count_inS_cols] at hs
  have ht := tail_le_sum (k + 1 - i) (distCols m cs)
  have e1 : (fun w => inS (cs.map Prod.fst) m w && !goodColor k i (agreeW (cs.map Prod.snd) w)) =
      fun w => inS (cs.map Prod.fst) m w &&
        !(decide (k + 1 - i ≤ agreeW (cs.map Prod.snd) w) &&
          !decide (k + i + 1 ≤ agreeW (cs.map Prod.snd) w)) := by
    funext w
    rw [goodColor_eq]
  rw [e1]
  unfold winVal
  omega

/-- **Bad words are a window of the agreement distribution.** -/
theorem count_bad (k i : Nat) (v2 v3 e : Word) (h1 : v2.length = v3.length)
    (h2 : v2.length = e.length) (m : Fin 9 → ColorCounts) :
    count (fun w => inS (typesOf v2 v3) m w && !goodColor k i (agreeW e w)) (words v2.length) =
      winVal (k + 1 - i) (k + i + 1) (distOf v2 v3 m e) := by
  have h := count_bad_cols k i (cols v2 v3 e) m
  rw [cols_fst v2 v3 e h1 h2, cols_snd v2 v3 e h1 h2, cols_length v2 v3 e h1 h2] at h
  exact h

/-! ## Further words constant on every type -/

/-- The histogram of type `t`, as symbol counts. -/
def histC (hist : BalancedNine.Histogram) (t : Fin 9) : ColorCounts := (hist t 0, hist t 1, hist t 2)

theorem symCode_lt (x : Digit) : symCode x < 3 := by cases x <;> decide

theorem comp_histC (hist : BalancedNine.Histogram) (t : Fin 9) (x : Digit) :
    comp (histC hist t) x = hist t ⟨symCode x, symCode_lt x⟩ := by
  cases x <;> rfl

/-- **Constant on types.** If a further word `e` reads `s t` on every column of type `t`, all
words of the product set have the same number of agreements with `e`. -/
theorem agree_const (v2 v3 : Word) (h1 : v2.length = v3.length) (m : Fin 9 → ColorCounts)
    (s : Fin 9 → Digit) (g : Digit → Digit → Digit) (hg : ∀ y z, g y z = s (typeOf y z))
    (w : Word) (hw : w.length = v2.length) (hS : inS (typesOf v2 v3) m w = true) :
    agreeW (List.zipWith g v2 v3) w = ((List.finRange 9).map fun t => comp (m t) (s t)).sum := by
  have he : (List.zipWith g v2 v3).length = v2.length := by
    simp [List.length_zipWith, h1]
  have h2 : v2.length = (List.zipWith g v2 v3).length := he.symm
  let cs := cols v2 v3 (List.zipWith g v2 v3)
  have hconst := cols_const s g hg v2 v3
  rw [← cols_snd v2 v3 _ h1 h2, agree_kinds (List.finRange 9) nodup_finRange9 cs
    (fun c _ => List.mem_finRange c.1) w]
  congr 1
  apply map_congr_mem
  intro t _
  have hlenT : (selectT (kindMask t cs) w).length = (esub t cs).length := by
    rw [selectT_length _ w (by rw [kindMask_length, cols_length v2 v3 _ h1 h2, hw]),
      nTrue_kindMask]
  rw [esub_const t s cs hconst, agreeW_replicate (s t) _ _ hlenT]
  have hm := List.all_eq_true.mp hS t (List.mem_finRange t)
  simp only [decide_eq_true_eq] at hm
  rw [kindMask_cols v2 v3 _ h1 h2, hm]

theorem total_eq_map (f : Fin 9 → Nat) : BalancedNine.total f = ((List.finRange 9).map f).sum := by
  simp [BalancedNine.total, List.finRange]

theorem agree_band (v2 v3 : Word) (h1 : v2.length = v3.length) (hist : BalancedNine.Histogram)
    (s : Fin 9 → Digit) (g : Digit → Digit → Digit) (hg : ∀ y z, g y z = s (typeOf y z))
    (pick : Fin 9 → Fin 3) (hpick : ∀ t, (⟨symCode (s t), symCode_lt (s t)⟩ : Fin 3) = pick t)
    (w : Word) (hw : w.length = v2.length) (hS : inS (typesOf v2 v3) (histC hist) w = true) :
    agreeW (List.zipWith g v2 v3) w = BalancedNine.colorTotal pick hist := by
  rw [agree_const v2 v3 h1 _ s g hg w hw hS, BalancedNine.colorTotal, total_eq_map]
  congr 1
  apply map_congr_mem
  intro t _
  rw [comp_histC, hpick]

/-- The phase picked for the first centre. -/
theorem selector0 (d : Digit) : ∀ t : Fin 9, (⟨symCode d, symCode_lt d⟩ : Fin 3) =
    TernaryPhaseBridge.selector 0 ⟨symCode d, symCode_lt d⟩ t := by
  cases d <;> decide

/-- The phase picked for the second centre: `v₁` reads `t / 3` on type `t`. -/
theorem selector1 (d : Digit) : ∀ t : Fin 9,
    (⟨symCode (addDigit (ofCode (t.val / 3)) d), symCode_lt _⟩ : Fin 3) =
      TernaryPhaseBridge.selector 1 ⟨symCode d, symCode_lt d⟩ t := by
  cases d <;> decide

/-- The phase picked for the third centre: `v₂` reads `t % 3` on type `t`. -/
theorem selector2 (d : Digit) : ∀ t : Fin 9,
    (⟨symCode (addDigit (ofCode (t.val % 3)) d), symCode_lt _⟩ : Fin 3) =
      TernaryPhaseBridge.selector 2 ⟨symCode d, symCode_lt d⟩ t := by
  cases d <;> decide

/-! ## Existence by counting -/

/-- `vⱼ = uⱼ - u₀`. -/
def vOf (ctr : Nat → Word) (j : Nat) : Word := differenceWord (ctr 0) (ctr j)

/-- The bad events for the centres `i = r + 4` with `r < L` and the three symbols. -/
def badPreds (k : Nat) (ctr : Nat → Word) (L : Nat) : List (Word → Bool) :=
  (List.range L).flatMap fun r =>
    [Digit.a, .b, .c].map fun d w => !goodColor k (r + 4) (agreeW (shiftWord d (vOf ctr (r + 3))) w)

theorem sum_map_flatMap {α β : Type} (f : α → List β) (g : β → Nat) :
    ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_map_flatMap f g l, List.map_cons,
      List.sum_cons]

theorem sum_map_le {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_map_le f g l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x List.mem_cons_self
    omega

theorem sum_map_mul (c : Nat) (f : Nat → Nat) :
    ∀ l : List Nat, (l.map fun x => c * f x).sum = c * (l.map f).sum
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_mul c f l, Nat.mul_add]

theorem sum_range_getD : ∀ l : List Nat, ((List.range l.length).map fun r => l.getD r 0).sum = l.sum
  | [] => rfl
  | x :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons,
      List.sum_cons]
    congr 1
    exact sum_range_getD l

theorem exists_of_count_lt {α : Type} (P Q : α → Bool) :
    ∀ xs : List α, count (fun x => P x && Q x) xs < count P xs →
      ∃ x ∈ xs, P x = true ∧ Q x = false
  | [], h => by simp [count] at h
  | x :: xs, h => by
    simp only [count] at h
    by_cases hp : P x = true
    · by_cases hq : Q x = true
      · obtain ⟨y, hy, h⟩ := exists_of_count_lt P Q xs (by simp [hp, hq, bit] at h; omega)
        exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
      · exact ⟨x, List.mem_cons_self, hp, by simpa using hq⟩
    · obtain ⟨y, hy, h⟩ := exists_of_count_lt P Q xs (by simp [hp, bit] at h; omega)
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem goodColor_late (k i x : Nat) (hi : 2 * k + 1 ≤ i) (hx : x ≤ 3 * k + 1) :
    goodColor k i x = true := by
  unfold goodColor
  simp only [decide_eq_true_eq]
  omega

/-- **Existence by counting.** Let every word of length `3k+1` in the set `P` be good for the
first three centres, and let the bad words of `P` for the centres `i = r + 4`
(`r < bounds.length`, with `2k ≤ bounds.length + 3`) be bounded by `bounds`. If
`3 · Σ bounds` is below the size of `P`, then some word is good for every centre. -/
theorem exists_good_word_of (k : Nat) (ctr : Nat → Word) (hl : ∀ j, (ctr j).length = 3 * k + 1)
    (P : Word → Bool)
    (hfirst : ∀ w : Word, w.length = 3 * k + 1 → P w = true → ∀ j, j < 3 → ∀ d : Digit,
      goodColor k (j + 1) (agreeW (shiftWord d (vOf ctr j)) w) = true)
    (bounds : List Nat) (hlen : 2 * k ≤ bounds.length + 3)
    (hbad : ∀ r, r < bounds.length → ∀ d : Digit,
      count (fun w => P w && !goodColor k (r + 4) (agreeW (shiftWord d (vOf ctr (r + 3))) w))
        (words (3 * k + 1)) ≤ bounds.getD r 0)
    (hsum : 3 * bounds.sum < count P (words (3 * k + 1))) :
    ∃ w : Word, w.length = 3 * k + 1 ∧
      ∀ j, j < 3 * k + 1 → good k (j + 1) (wordCounts (differenceWord (ctr j) w)) = true := by
  have hv : ∀ j, (vOf ctr j).length = 3 * k + 1 := fun j =>
    (differences_length _ _ ((hl 0).trans (hl j).symm)).trans (hl 0)
  let fs := badPreds k ctr bounds.length
  -- the union bound
  have hcount : count (fun w => P w && over fs w) (words (3 * k + 1)) <
      count P (words (3 * k + 1)) := by
    have hle := count_and_over_le (words (3 * k + 1)) P fs
    have hfs : (fs.map fun f => count (fun x => P x && f x) (words (3 * k + 1))).sum ≤
        3 * bounds.sum := by
      rw [← sum_range_getD bounds, ← sum_map_mul]
      simp only [fs, badPreds]
      rw [sum_map_flatMap]
      apply sum_map_le
      intro r hr
      have hr' := List.mem_range.mp hr
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have ea := hbad r hr' .a
      have eb := hbad r hr' .b
      have ec := hbad r hr' .c
      omega
    calc count (fun w => P w && over fs w) (words (3 * k + 1))
        ≤ (fs.map fun f => count (fun x => P x && f x) (words (3 * k + 1))).sum := hle
      _ ≤ 3 * bounds.sum := hfs
      _ < count P (words (3 * k + 1)) := hsum
  obtain ⟨w', hw'mem, hP, hover⟩ := exists_of_count_lt P (over fs) _ hcount
  have hw' : w'.length = 3 * k + 1 := (mem_words_iff_length w' _).mp hw'mem
  refine ⟨restoreWord (ctr 0) w', by rw [restore_length _ _ ((hl 0).trans hw'.symm), hl], ?_⟩
  intro j hj
  rw [differences_restore (ctr 0) (ctr j) w' ((hl 0).trans (hl j).symm) ((hl 0).trans hw'.symm)]
  have hvj : (vOf ctr j).length = w'.length := (hv j).trans hw'.symm
  -- it suffices that every symbol count is in the band
  suffices hd : ∀ d : Digit, goodColor k (j + 1) (agreeW (shiftWord d (vOf ctr j)) w') = true by
    rw [show differenceWord (ctr 0) (ctr j) = vOf ctr j from rfl]
    unfold good wordCounts
    rw [tally_differenceWord .a _ _ hvj, tally_differenceWord .b _ _ hvj,
      tally_differenceWord .c _ _ hvj, hd .a, hd .b, hd .c]
    rfl
  intro d
  by_cases hj3 : j < 3
  · -- the first three centres: the hypothesis on `P`
    exact hfirst w' hw' hP j hj3 d
  · by_cases hjk : j + 1 ≤ 2 * k
    · -- the centres `4 ≤ i ≤ 2k`: the union bound
      have hr : j - 3 < bounds.length := by omega
      have hmem : (fun w => !goodColor k (j - 3 + 4) (agreeW (shiftWord d (vOf ctr (j - 3 + 3))) w))
          ∈ fs := by
        simp only [fs, badPreds, List.mem_flatMap, List.mem_range]
        refine ⟨j - 3, hr, ?_⟩
        cases d <;> simp
      have hf : (!goodColor k (j - 3 + 4) (agreeW (shiftWord d (vOf ctr (j - 3 + 3))) w')) = false := by
        simp only [over, List.any_eq_false] at hover
        simpa using hover _ hmem
      rw [show j - 3 + 4 = j + 1 by omega, show j - 3 + 3 = j by omega] at hf
      simpa using hf
    · -- the centres `i ≥ 2k + 1`
      apply goodColor_late k (j + 1) _ (by omega)
      have := agreeW_le (shiftWord d (vOf ctr j)) w'
      rw [shiftWord_length, hv] at this
      exact this

/-- **The first three centres** are good for every word of the product set over the nine
types, when the type histograms `hist` satisfy the three initial bands. -/
theorem first_three_hist (k : Nat) (ctr : Nat → Word) (hl : ∀ j, (ctr j).length = 3 * k + 1)
    (hist : BalancedNine.Histogram)
    (hbands : ∀ i d, BalancedNine.Band k (i.val + 1)
      (BalancedNine.colorTotal (TernaryPhaseBridge.selector i d) hist))
    (w' : Word) (hw' : w'.length = 3 * k + 1)
    (hP : inS (typesOf (vOf ctr 1) (vOf ctr 2)) (histC hist) w' = true)
    (j : Nat) (hj3 : j < 3) (d : Digit) :
    goodColor k (j + 1) (agreeW (shiftWord d (vOf ctr j)) w') = true := by
  have hv : ∀ j, (vOf ctr j).length = 3 * k + 1 := fun j =>
    (differences_length _ _ ((hl 0).trans (hl j).symm)).trans (hl 0)
  let v2 := vOf ctr 1
  let v3 := vOf ctr 2
  have h1 : v2.length = v3.length := (hv 1).trans (hv 2).symm
  have hwl : w'.length = v2.length := hw'.trans (hv 1).symm
  have hband : ∀ (i : Fin 3) (g : Digit → Digit → Digit) (s : Fin 9 → Digit),
      (∀ y z, g y z = s (typeOf y z)) →
      (∀ t, (⟨symCode (s t), symCode_lt (s t)⟩ : Fin 3) =
        TernaryPhaseBridge.selector i ⟨symCode d, symCode_lt d⟩ t) →
      shiftWord d (vOf ctr i.val) = List.zipWith g v2 v3 →
      goodColor k (i.val + 1) (agreeW (shiftWord d (vOf ctr i.val)) w') = true := by
    intro i g s hg hpick hword
    rw [hword, agree_band v2 v3 h1 hist s g hg _ hpick w' hwl hP]
    have := hbands i ⟨symCode d, symCode_lt d⟩
    unfold goodColor BalancedNine.Band at *
    simpa using this
  have hsel0 := selector0 d
  have hsel1 := selector1 d
  have hsel2 := selector2 d
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · refine hband 0 (fun _ _ => d) (fun _ => d) (fun _ _ => rfl) hsel0 ?_
    show shiftWord d (vOf ctr 0) = _
    rw [zipWith_const d v2 v3 h1, hv 1]
    simp only [vOf, differences_self, hl 0, shiftWord, List.map_replicate]
    cases d <;> rfl
  · refine hband 1 (fun y _ => addDigit y d) (fun t => addDigit (ofCode (t.val / 3)) d)
      (fun y z => by rw [ofCode_typeOf_div]) hsel1 ?_
    rw [zipWith_left (fun y => addDigit y d) v2 v3 h1]
    rfl
  · refine hband 2 (fun _ z => addDigit z d) (fun t => addDigit (ofCode (t.val % 3)) d)
      (fun y z => by rw [ofCode_typeOf_mod]) hsel2 ?_
    rw [zipWith_right (fun z => addDigit z d) v2 v3 h1]
    rfl

/-- **Existence by counting** over the product set of the nine types. Let `hist` satisfy the
three initial bands, and let the bad counts of the centres `i = r + 4` (`r < bounds.length`)
be bounded by `bounds`, with `2k ≤ bounds.length + 3`. If `3 · Σ bounds` is below the size of
the product set, then some word is good for every centre. -/
theorem exists_good_word (k : Nat) (ctr : Nat → Word) (hl : ∀ j, (ctr j).length = 3 * k + 1)
    (hist : BalancedNine.Histogram)
    (hbands : ∀ i d, BalancedNine.Band k (i.val + 1)
      (BalancedNine.colorTotal (TernaryPhaseBridge.selector i d) hist))
    (bounds : List Nat) (hlen : 2 * k ≤ bounds.length + 3)
    (hwin : ∀ r, r < bounds.length → ∀ d : Digit,
      winVal (k + 1 - (r + 4)) (k + (r + 4) + 1)
        (distOf (vOf ctr 1) (vOf ctr 2) (histC hist) (shiftWord d (vOf ctr (r + 3)))) ≤
          bounds.getD r 0)
    (hsum : 3 * bounds.sum < (distOf (vOf ctr 1) (vOf ctr 2) (histC hist) (vOf ctr 1)).sum) :
    ∃ w : Word, w.length = 3 * k + 1 ∧
      ∀ j, j < 3 * k + 1 → good k (j + 1) (wordCounts (differenceWord (ctr j) w)) = true := by
  have hv : ∀ j, (vOf ctr j).length = 3 * k + 1 := fun j =>
    (differences_length _ _ ((hl 0).trans (hl j).symm)).trans (hl 0)
  have h1 : (vOf ctr 1).length = (vOf ctr 2).length := (hv 1).trans (hv 2).symm
  have hn : 3 * k + 1 = (vOf ctr 1).length := (hv 1).symm
  refine exists_good_word_of k ctr hl (inS (typesOf (vOf ctr 1) (vOf ctr 2)) (histC hist))
    (first_three_hist k ctr hl hist hbands) bounds hlen (fun r hr d => ?_) ?_
  · rw [hn, count_bad k (r + 4) _ _ _ h1 (by rw [shiftWord_length, hv, hv]) (histC hist)]
    exact hwin r hr d
  · rw [hn, count_inS _ _ (vOf ctr 1) h1 rfl (histC hist)]
    exact hsum

/-- The centres of `TokushigeProblem.Statement`, indexed from `0` and extended by `u₀`. -/
def ctrOf {n : Nat} (u : Fin n → Word) (u0 : Word) (j : Nat) : Word :=
  if h : j < n then u ⟨j, h⟩ else u0

/-- **The statement's conclusion from the band form.** -/
theorem statement_witness (k : Nat) (u : Fin (3 * k + 1) → Word)
    (hu : ∀ j, (u j).length = 3 * k + 1) (w : Word) (hw : w.length = 3 * k + 1)
    (hg : ∀ j, j < 3 * k + 1 →
      good k (j + 1) (wordCounts (differenceWord (ctrOf u (u ⟨0, by omega⟩) j) w)) = true) :
    ∀ j : Fin (3 * k + 1), g3 (3 * k + 1) (u j) w < 3 * (j.val + 1) := by
  intro j
  have h := hg j.val j.isLt
  simp only [ctrOf, j.isLt, ↓reduceDIte] at h
  exact (g3_lt_iff k (j.val + 1) (u j) w (hu j) hw).2 h

theorem ctrOf_length {n : Nat} (u : Fin n → Word) (u0 : Word) (hu : ∀ j, (u j).length = n)
    (h0 : u0.length = n) (j : Nat) : (ctrOf u u0 j).length = n := by
  unfold ctrOf
  split
  · exact hu _
  · exact h0

/-! ## Profiles -/

/-- The nine-type profile of the first three centres: the number of columns `x` of each type
`3·(u₁ - u₀)[x] + (u₂ - u₀)[x]`. -/
def profile (u0 u1 u2 : Word) (t : Fin 9) : Nat :=
  (typesOf (differenceWord u0 u1) (differenceWord u0 u2)).count t

theorem total_indicator : ∀ x : Fin 9, BalancedNine.total (fun t => if (x == t) = true then 1 else 0) = 1 := by
  decide

theorem total_count : ∀ l : List (Fin 9), BalancedNine.total (fun t => l.count t) = l.length
  | [] => by simp only [List.count_nil, List.length_nil]; decide
  | x :: l => by
    simp only [List.count_cons, List.length_cons]
    rw [BalancedNine.total_add, total_count l]
    have := total_indicator x
    simp only [beq_iff_eq] at this ⊢
    omega

theorem profile_total (u0 u1 u2 : Word) (h1 : u0.length = u1.length) (h2 : u0.length = u2.length) :
    BalancedNine.N (profile u0 u1 u2) = u0.length := by
  unfold BalancedNine.N profile
  rw [total_count, typesOf_length _ _ (by rw [differences_length _ _ h1, differences_length _ _ h2]),
    differences_length _ _ h1]

/-- The symbol counts of a further word on the columns of type `t` form a centre histogram
of size `(typesOf v2 v3).count t`. -/
theorem wordCounts_esub_mem (v2 v3 e : Word) (h1 : v2.length = v3.length)
    (h2 : v2.length = e.length) (t : Fin 9) :
    wordCounts (esub t (cols v2 v3 e)) ∈ TernaryNumericRows.simplex ((typesOf v2 v3).count t) := by
  rw [← cols_fst v2 v3 e h1 h2, ← esub_length_count]
  rcases hwc : wordCounts (esub t (cols v2 v3 e)) with ⟨a, b, c⟩
  rw [TernaryNumericRows.mem_simplex]
  have := TernaryNumericRows.wordCounts_total (esub t (cols v2 v3 e))
  rw [hwc] at this
  exact this

end TokushigeProduct

#print axioms TokushigeProduct.count_bad
#print axioms TokushigeProduct.agree_band
#print axioms TokushigeProduct.exists_good_word
#print axioms TokushigeProduct.statement_witness
#print axioms TokushigeProduct.profile_total
#print axioms TokushigeProduct.wordCounts_esub_mem
