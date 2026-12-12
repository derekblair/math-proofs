import Mathproofs.Combinatorics.TernaryPackedCoeff
import Mathproofs.Combinatorics.TernaryPackedWindows
import Mathproofs.Combinatorics.TernaryBandDisjoint

/-!
# Joint distributions of two difference colours, and their aggregate bad-word weight

For a block centre `c` and a tested histogram `m`, `distJ m (wordCounts c)` records the joint
counts of differences `0` and `1`. Its coefficient at `23 * x + y` counts the block words with
histogram `m` having `x` differences of colour `0` and `y` of colour `1`. The third difference
count is determined by the block size. Multiplication of packed numbers remains convolution.

The words of a product set that fail the band of a later centre are counted by `badL`. For a
window `r`, `badL` is the weighted sum `Σ_c D[c] · winW r c` over the digits, so it is one
coefficient of the product of the packed distribution with the reversed weight vector
(`winP_enc`). The kernel reads that coefficient with one multiplication, a shift and a mask.

Products of bank elements are enumerated group by group. A group of equally sized blocks
contributes the products of its nondecreasing selections (`JTask`, `JTask.branches`,
`taskShards`); `leaves_mem` shows that every product of bank elements is a leaf of the initial
task, and `taskOK_of_shards` that the leaves of a task are the leaves of the tasks at any
depth. So a bound checked on the leaves of all tasks at a fixed depth holds for every product.
-/

namespace TokushigeJoint

open TernaryCover TernaryContingency TernaryNumericRows PackedConv PackedCoeff BlockDist
open PackedWindows
open ExactPairConvolution (dot weighted)
open HammingCover (sumTo sumTo_congr sumTo_zero sumTo_add sumTo_swap)

/-- The two difference counts, packed as one coefficient index. -/
def diffCode (c u : Word) : Nat :=
  23 * (wordCounts (differenceWord c u)).1 + (wordCounts (differenceWord c u)).2.1

/-- Contingency tables with tested histogram `m` and joint difference code `code`. -/
def jointEvent (m : ColorCounts) (code : Nat) (t : CellCounts) : Bool :=
  decide ((t.1.1 + t.2.1.1 + t.2.2.1 = m.1 ∧ t.1.2.1 + t.2.1.2.1 + t.2.2.2.1 = m.2.1 ∧
    t.1.2.2 + t.2.1.2.2 + t.2.2.2.2 = m.2.2) ∧
    23 * (t.1.1 + t.2.1.2.1 + t.2.2.2.2) + (t.1.2.1 + t.2.1.2.2 + t.2.2.1) = code)

theorem decide_conj (a b : Prop) [Decidable a] [Decidable b] :
    (decide a && decide b) = decide (a ∧ b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- The joint difference distribution of a block. -/
def distJ (m h : ColorCounts) : List Nat :=
  (List.range (24 * (h.1 + h.2.1 + h.2.2) + 1)).map fun code =>
    numericTableProducts h.1 h.2.1 h.2.2 (jointEvent m code)

theorem distJ_length (m h : ColorCounts) :
    (distJ m h).length = 24 * (h.1 + h.2.1 + h.2.2) + 1 := by
  simp [distJ]

theorem difference_length (c u : Word) (h : c.length = u.length) :
    (differenceWord c u).length = c.length := by
  induction c generalizing u with
  | nil => rfl
  | cons x xs ih =>
    cases u with
    | nil => cases h
    | cons y ys =>
      simp only [differenceWord, List.length_cons]
      rw [ih ys (Nat.succ.inj h)]

theorem diffCode_lt (c u : Word) (h : c.length = u.length) :
    diffCode c u < 24 * c.length + 1 := by
  have ht := wordCounts_total (differenceWord c u)
  rw [difference_length c u h] at ht
  unfold diffCode
  omega

theorem count_joint (m : ColorCounts) (code : Nat) (c : Word) :
    count (fun u => decide (wordCounts u = m) && decide (diffCode c u = code))
      (words c.length) = numericTableProducts (tally .a c) (tally .b c) (tally .c c)
        (jointEvent m code) := by
  rcases m with ⟨m1, m2, m3⟩
  have h := numeric_count_balanced_differences c (fun w d =>
    decide (w = (m1, m2, m3) ∧ 23 * d.1 + d.2.1 = code))
  unfold diffCode jointEvent
  rw [count_congr_mem (q := fun u => decide (wordCounts u = (m1, m2, m3) ∧
    23 * (wordCounts (differenceWord c u)).1 + (wordCounts (differenceWord c u)).2.1 = code))]
  · simpa only [columnCounts, cyclicCounts, Prod.mk.injEq] using h
  · intro u hu
    exact decide_conj _ _

theorem count_joint_zero (m : ColorCounts) (code : Nat) (c : Word)
    (hk : 24 * c.length + 1 ≤ code) :
    count (fun u => decide (wordCounts u = m) && decide (diffCode c u = code))
      (words c.length) = 0 := by
  rw [count_congr_mem (q := fun _ => false)]
  · exact count_false _
  · intro u hu
    have hlt := diffCode_lt c u ((mem_words_iff_length u _).mp hu).symm
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact Or.inr (by omega)

theorem distJ_getD (m : ColorCounts) (c : Word) (code : Nat) :
    (distJ m (wordCounts c)).getD code 0 =
      count (fun u => decide (wordCounts u = m) && decide (diffCode c u = code))
        (words c.length) := by
  have ht := wordCounts_total c
  by_cases hk : code < 24 * c.length + 1
  · rw [count_joint]
    simp only [distJ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
      (show code < 24 * ((wordCounts c).1 + (wordCounts c).2.1 + (wordCounts c).2.2) + 1 by
        omega), Option.map_some, Option.getD_some]
    rfl
  · rw [count_joint_zero m code c (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by rw [distJ_length]; omega)]
    rfl

theorem distJ_wordCounts (m : ColorCounts) (c : Word) :
    distJ m (wordCounts c) = (List.range (24 * c.length + 1)).map fun code =>
      count (fun u => decide (wordCounts u = m) && decide (diffCode c u = code))
        (words c.length) := by
  unfold distJ
  rw [wordCounts_total]
  congr 1
  funext code
  rw [count_joint]
  rfl

theorem distJ_sum (m h : ColorCounts) :
    (distJ m h).sum = TernaryMultinomial.multinomial (h.1 + h.2.1 + h.2.2) m.1 m.2.1 m.2.2 := by
  have e := distJ_wordCounts m (wordOf h)
  rw [wordCounts_wordOf, length_wordOf] at e
  rw [e, sum_map_range, sumTo_count_split (fun u => decide (wordCounts u = m))
    (diffCode (wordOf h)) (24 * (h.1 + h.2.1 + h.2.2) + 1)
    (words (h.1 + h.2.1 + h.2.2)) (fun u hu => by
      have hlen := (length_wordOf h).trans ((mem_words_iff_length u _).mp hu).symm
      have hlt := diffCode_lt _ _ hlen
      rwa [length_wordOf] at hlt),
    ← TernaryMultinomial.exact_multinomial, ← count_eq_exact, count_map]

/-- The third row of a table is forced; the weight carries the joint difference code. -/
def jointPickZ (B : Nat) (m h x y : ColorCounts) : Nat :=
  if x.1 + y.1 ≤ m.1 ∧ x.2.1 + y.2.1 ≤ m.2.1 ∧ x.2.2 + y.2.2 ≤ m.2.2 ∧
      (m.1 - x.1 - y.1) + (m.2.1 - x.2.1 - y.2.1) + (m.2.2 - x.2.2 - y.2.2) = h.2.2 then
    TernaryMultinomial.multinomial h.2.2 (m.1 - x.1 - y.1) (m.2.1 - x.2.1 - y.2.1)
        (m.2.2 - x.2.2 - y.2.2) *
      B ^ (23 * (x.1 + y.2.1 + (m.2.2 - x.2.2 - y.2.2)) +
        (x.2.1 + y.2.2 + (m.1 - x.1 - y.1)))
  else 0

/-- `enc B (distJ m h)`, summing over the first two rows. -/
def jointP (B : Nat) (m h : ColorCounts) : Nat :=
  dot (numericHistogram h.1) fun x => dot (numericHistogram h.2.1) fun y => jointPickZ B m h x y

theorem dot_third_joint (B : Nat) (m h x y : ColorCounts) (N : Nat)
    (hN : (x.1 + y.1 ≤ m.1 ∧ x.2.1 + y.2.1 ≤ m.2.1 ∧ x.2.2 + y.2.2 ≤ m.2.2 ∧
      (m.1 - x.1 - y.1) + (m.2.1 - x.2.1 - y.2.1) + (m.2.2 - x.2.2 - y.2.2) = h.2.2) →
      23 * (x.1 + y.2.1 + (m.2.2 - x.2.2 - y.2.2)) +
        (x.2.1 + y.2.2 + (m.1 - x.1 - y.1)) < N) :
    dot (numericHistogram h.2.2) (fun z => sumTo (fun code =>
      bit (jointEvent m code (x, y, z)) * B ^ code) N) = jointPickZ B m h x y := by
  rcases m with ⟨m1, m2, m3⟩
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  dsimp only at hN
  unfold numericHistogram
  let z0 : ColorCounts := (m1 - x1 - y1, m2 - x2 - y2, m3 - x3 - y3)
  let ok : Prop := x1 + y1 ≤ m1 ∧ x2 + y2 ≤ m2 ∧ x3 + y3 ≤ m3
  rw [dot_map_congr (simplex h.2.2) _ (g := fun z => if z = z0 then
      (if ok then B ^ (23 * (x1 + y2 + z0.2.2) + (x2 + y3 + z0.1)) else 0) else 0)]
  · rw [dot_pick _ _ z0 _ (simplex_nodup _)]
    unfold jointPickZ
    simp only [z0, ok, mem_simplex]
    by_cases hok : x1 + y1 ≤ m1 ∧ x2 + y2 ≤ m2 ∧ x3 + y3 ≤ m3
    · by_cases hs : m1 - x1 - y1 + (m2 - x2 - y2) + (m3 - x3 - y3) = h.2.2
      · simp [hok, hs]
      · simp [hok, hs]
    · by_cases hs : m1 - x1 - y1 + (m2 - x2 - y2) + (m3 - x3 - y3) = h.2.2
      · simp only [hs, ite_true, hok, ite_false, Nat.mul_zero]
        rw [ite_eq_right (by omega)]
      · simp only [hs, ite_false, hok]
        rw [ite_eq_right (by omega)]
  · intro z hz
    rcases z with ⟨z1, z2, z3⟩
    have hz' := (mem_simplex _ _ _ _).mp hz
    simp only [jointEvent]
    rw [sumTo_bit_pow]
    by_cases hc : (x1 + y1 + z1 = m1 ∧ x2 + y2 + z2 = m2 ∧ x3 + y3 + z3 = m3)
    · have he : (z1, z2, z3) = z0 := by
        simp only [z0, Prod.mk.injEq]
        omega
      have hok : ok := by simp only [ok]; omega
      have hN' := hN (by exact ⟨hok.1, hok.2.1, hok.2.2, by omega⟩)
      have he1 : z1 = z0.1 := congrArg Prod.fst he
      have he2 : z2 = z0.2.1 := congrArg (fun z => z.2.1) he
      have he3 : z3 = z0.2.2 := congrArg (fun z => z.2.2) he
      have hlt : 23 * (x1 + y2 + z0.2.2) + (x2 + y3 + z0.1) < N := by
        simpa only [z0] using hN'
      simp only [he1, he2, he3] at hc ⊢
      simp [hc, hlt, hok]
    · rw [ite_eq_right (fun h => hc h.1)]
      by_cases he : (z1, z2, z3) = z0
      · rw [ite_eq_left he]
        simp only [z0, Prod.mk.injEq] at he
        rw [ite_eq_right (by simp only [ok]; omega)]
      · rw [ite_eq_right he]

theorem jointP_eq (B : Nat) (m h : ColorCounts) : jointP B m h = enc B (distJ m h) := by
  unfold distJ
  rw [enc_range]
  unfold numericTableProducts
  simp only [← dot_mul_right]
  rw [← dot_sumTo]
  unfold jointP
  apply dot_map_congr
  intro x hx
  rw [← dot_sumTo]
  apply dot_map_congr
  intro y hy
  rw [← dot_sumTo]
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  have hx' := (mem_simplex _ _ _ _).mp hx
  have hy' := (mem_simplex _ _ _ _).mp hy
  exact (dot_third_joint B m h (x1, x2, x3) (y1, y2, y3) _ (by
    intro hok
    rcases hok with ⟨h1, h2, h3, hs⟩
    have hm1 : x1 + y1 + (m.1 - x1 - y1) = m.1 := by
      rw [Nat.sub_sub]
      exact Nat.add_sub_of_le h1
    have hm2 : x2 + y2 + (m.2.1 - x2 - y2) = m.2.1 := by
      rw [Nat.sub_sub]
      exact Nat.add_sub_of_le h2
    have hm3 : x3 + y3 + (m.2.2 - x3 - y3) = m.2.2 := by
      rw [Nat.sub_sub]
      exact Nat.add_sub_of_le h3
    have hsum : m.1 + m.2.1 + m.2.2 = h.1 + h.2.1 + h.2.2 := by
      calc
        m.1 + m.2.1 + m.2.2 = (x1 + x2 + x3) + (y1 + y2 + y3) +
            ((m.1 - x1 - y1) + (m.2.1 - x2 - y2) + (m.2.2 - x3 - y3)) := by
          rw [← hm1, ← hm2, ← hm3]
          omega
        _ = h.1 + h.2.1 + h.2.2 := by rw [hx', hy', hs]
    omega)).symm

/-- The bad-word weight of a joint distribution for the band `(lo, hi)`. -/
def badL (lo hi : Nat) (D : List Nat) : Nat :=
  (D.mapIdx fun code d => d * TernaryBands.bad lo hi (code / 23) (code % 23)
    (22 - code / 23 - code % 23)).sum

theorem bad_le_one (lo hi a b c : Nat) : TernaryBands.bad lo hi a b c ≤ 1 := by
  unfold TernaryBands.bad TernaryBands.bit
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem mapIdx_sum_eq_sumTo (f : Nat → Nat → Nat) : ∀ (D : List Nat) (a : Nat),
    (D.mapIdx fun i d => f (i + a) d).sum =
      sumTo (fun i => f (i + a) (D.getD i 0)) D.length
  | [], a => rfl
  | d :: D, a => by
    rw [List.mapIdx_cons, List.sum_cons, List.length_cons, sumTo_head]
    simp only [Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ]
    simpa only [Nat.add_assoc] using
      congrArg (fun z => f a d + z) (mapIdx_sum_eq_sumTo f D (1 + a))

theorem badL_eq_sumTo (lo hi : Nat) (D : List Nat) :
    badL lo hi D = sumTo (fun code => D.getD code 0 *
      TernaryBands.bad lo hi (code / 23) (code % 23) (22 - code / 23 - code % 23)) D.length := by
  unfold badL
  simpa using (mapIdx_sum_eq_sumTo (fun code d => d * TernaryBands.bad lo hi (code / 23)
    (code % 23) (22 - code / 23 - code % 23)) D 0)

/-! ## Weights read from a packed distribution -/

/-- The reversed weight vector of `G`, as a packed number. -/
def RstarOf (B : Nat) (G : List Nat) : Nat := enc B ((List.range G.length).map fun u => G.getD (G.length - 1 - u) 0)

/-- The correlation of a packed distribution with the weight vector `G`: the coefficient at
`G.length - 1` of the product with the reversed weights, in base `2 ^ w`. -/
def corrP (w : Nat) (G : List Nat) (q : Nat) : Nat :=
  ((q * RstarOf (2 ^ w) G) >>> (w * (G.length - 1))) % 2 ^ w

set_option exponentiation.threshold 1000 in
theorem corrP_eq_coeff (w : Nat) (G : List Nat) (x : Nat) :
    corrP w G x = (x * RstarOf (2 ^ w) G / (2 ^ w) ^ (G.length - 1)) % 2 ^ w := by
  unfold corrP
  rw [Nat.shiftRight_eq_div_pow, ← Nat.pow_mul]

theorem getD_rev (G : List Nat) (i : Nat) :
    ((List.range G.length).map fun u => G.getD (G.length - 1 - u) 0).getD i 0 =
      if i < G.length then G.getD (G.length - 1 - i) 0 else 0 := getD_map_range _ _ _

/-- Every coefficient of a distribution convolved with a reversed weight vector whose entries
are at most `M` is at most `M` times its mass. -/
theorem getD_conv_rev_le (M : Nat) (D G : List Nat) (hG : ∀ i, G.getD i 0 ≤ M) (j : Nat) :
    (conv D ((List.range G.length).map fun u => G.getD (G.length - 1 - u) 0)).getD j 0 ≤
      M * D.sum := by
  rw [getD_conv_sum _ D j]
  calc
    sumTo (fun k => D.getD k 0 *
        getDSub ((List.range G.length).map fun u => G.getD (G.length - 1 - u) 0) j k) D.length ≤
        sumTo (fun k => D.getD k 0 * M) D.length := by
      apply sumTo_le
      intro k _
      rw [getDSub]
      split
      · rw [getD_rev]
        split
        · exact Nat.mul_le_mul (Nat.le_refl _) (hG _)
        · exact Nat.mul_le_mul (Nat.le_refl _) (Nat.zero_le _)
      · simp
    _ = sumTo (fun i => D.getD i 0) D.length * M := sumTo_mul_right _ _ _
    _ = M * D.sum := by rw [sumTo_getD, Nat.mul_comm]

theorem sumTo_trim (f : Nat → Nat) : ∀ {n m : Nat}, n ≤ m → (∀ i, n ≤ i → i < m → f i = 0) →
    sumTo f m = sumTo f n
  | 0, 0, _, _ => rfl
  | n + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | n, m + 1, h, hf => by
    by_cases hnm : n = m + 1
    · subst hnm
      rfl
    · rw [sumTo, sumTo_trim f (n := n) (m := m) (by omega) (fun i hi hi' => hf i hi (by omega)),
        hf m (by omega) (by omega)]
      exact (Nat.add_zero _).symm

/-- **The weighted sum of the digits of a packed distribution**, read as one coefficient. -/
theorem corr_enc (w : Nat) (D G : List Nat) (hpos : 2 ≤ 2 ^ w) (hG : ∀ g ∈ G, g < 2 ^ w)
    (hlen : D.length ≤ G.length) (hD : ∀ d ∈ D, d < 2 ^ w)
    (hk : ∀ j ≤ G.length - 1, (conv D ((List.range G.length).map fun u =>
        G.getD (G.length - 1 - u) 0)).getD j 0 < 2 ^ w) :
    corrP w G (enc (2 ^ w) D) = sumTo (fun c => D.getD c 0 * G.getD c 0) G.length := by
  have hg' : ∀ g ∈ (List.range G.length).map fun u => G.getD (G.length - 1 - u) 0, g < 2 ^ w := by
    intro g hg
    obtain ⟨u, hu, hgu⟩ := List.mem_map.mp hg
    have hu' : u < G.length := List.mem_range.mp hu
    have hgu' : g = G.getD (G.length - 1 - u) 0 := by simpa using hgu.symm
    rw [hgu']
    have hi : G.length - 1 - u < G.length := by omega
    exact hG _ (mem_of_getD hi)
  have hrev := getD_enc_mul_prefix (B := 2 ^ w) (D := D)
    (G := (List.range G.length).map fun u => G.getD (G.length - 1 - u) 0) hpos hD hg'
    (G.length - 1) hk
  rw [corrP_eq_coeff, RstarOf, hrev, getD_conv_sum, sumTo_trim (fun c => D.getD c 0 * G.getD c 0)
    hlen (fun i hi _ => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none, Nat.zero_mul])]
  apply sumTo_congr
  intro k hk
  have hk' : k ≤ G.length - 1 := by omega
  have hk'' : G.length - 1 - k < G.length := by omega
  simp only [getDSub, hk', ite_true, getD_rev, hk'', ite_true, Nat.sub_sub_self hk']

/-- **The weights of a packed distribution with entries below `M`: the needed coefficient bound.** -/
theorem corr_enc_le (w : Nat) (D G : List Nat) (hw : 11 < 2 ^ w) (hG : ∀ i, G.getD i 0 ≤ 11)
    (hlen : D.length ≤ G.length) (hD : ∀ d ∈ D, d < 2 ^ w) (hsum : 11 * D.sum < 2 ^ w) :
    corrP w G (enc (2 ^ w) D) = sumTo (fun c => D.getD c 0 * G.getD c 0) G.length := by
  have hg : ∀ g ∈ G, g < 2 ^ w := by
    intro g hg
    have hg' : G.getD (G.idxOf g) 0 = g := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hg)]
      simp
    have := hG (G.idxOf g)
    rw [hg'] at this
    omega
  refine corr_enc w D G (by omega) hg hlen hD
    (fun j _ => Nat.lt_of_le_of_lt (getD_conv_rev_le 11 D G hG j) hsum)

/-- The bad-word weight of window `r` as a weight vector over the 529 final codes. -/
def winW (r : Nat) : List Nat :=
  (List.range 529).map fun c =>
    TernaryBands.bad (8 - (r + 4)) (7 + (r + 4)) (c / 23) (c % 23) (22 - c / 23 - c % 23)

theorem winW_length (r : Nat) : (winW r).length = 529 := by simp [winW]

theorem getD_winW (r c : Nat) : (winW r).getD c 0 =
    if c < 529 then TernaryBands.bad (8 - (r + 4)) (7 + (r + 4)) (c / 23) (c % 23)
      (22 - c / 23 - c % 23) else 0 := getD_map_range _ _ _

theorem winW_le (r i : Nat) : (winW r).getD i 0 ≤ 11 := by
  rw [getD_winW]
  split
  · exact Nat.le_trans (bad_le_one _ _ _ _ _) (by omega)
  · exact Nat.zero_le _

set_option maxRecDepth 4000 in
/-- **The bad-word weight of window `r` of a packed distribution**: the correlation with the
reversed window weights. -/
theorem corrP_winW_enc (w : Nat) (D : List Nat) (r : Nat) (hw : 11 < 2 ^ w)
    (hlen : D.length ≤ 529) (hD : ∀ d ∈ D, d < 2 ^ w) (hsum : 11 * D.sum < 2 ^ w) :
    corrP w (winW r) (enc (2 ^ w) D) = badL (8 - (r + 4)) (7 + (r + 4)) D := by
  rw [corr_enc_le w D (winW r) hw (winW_le r) hlen hD hsum, winW_length, badL_eq_sumTo,
    sumTo_trim (fun c => D.getD c 0 * (winW r).getD c 0) hlen]
  · apply sumTo_congr
    intro c hc
    simp only [getD_winW, show c < 529 by omega, ite_true]
  · intro i hi _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none, Nat.zero_mul]

/-- The bad-word weight of window `r` of a packed distribution in base `2 ^ w`, with the
packed reversed weights `R` given as a constant. -/
def winP (w : Nat) (R : Nat) (q : Nat) : Nat := ((q * R) >>> (w * 528)) % 2 ^ w

set_option maxRecDepth 4000 in
theorem winP_enc (w : Nat) (D : List Nat) (r : Nat) (R : Nat)
    (hR : R = RstarOf (2 ^ w) (winW r)) (hw : 11 < 2 ^ w) (hlen : D.length ≤ 529)
    (hD : ∀ d ∈ D, d < 2 ^ w) (hsum : 11 * D.sum < 2 ^ w) :
    winP w R (enc (2 ^ w) D) = badL (8 - (r + 4)) (7 + (r + 4)) D := by
  unfold winP
  rw [hR]
  exact corrP_winW_enc w D r hw hlen hD hsum

/-! ## Lengths of convolutions -/

theorem list_length_pos {α : Type} {D : List α} (h : D ≠ []) : 0 < D.length := by
  cases D with
  | nil => exact (h rfl).elim
  | cons d D => simp

theorem length_addL : ∀ (A C : List Nat), (addL A C).length = max A.length C.length
  | [], C => by simp [addL]
  | a :: A, [] => by simp [addL]
  | a :: A, c :: C => by simp [addL, length_addL A C]

theorem conv_length (P D : List Nat) (hP : P ≠ []) (hD : D ≠ []) :
    (conv P D).length = P.length + D.length - 1 := by
  induction P with
  | nil => exact (hP rfl).elim
  | cons p P ih =>
    by_cases h : P = []
    · subst P
      have hlen : 0 < D.length := list_length_pos hD
      simp [conv, length_addL, Nat.max_eq_left hlen]
    · have hPn : 0 < P.length := list_length_pos h
      have hDn : 0 < D.length := list_length_pos hD
      simp only [conv, length_addL, List.length_map, List.length_cons, ih h]
      omega

theorem convNest_ne_nil : ∀ (Ds : List (List Nat)), (∀ D ∈ Ds, D ≠ []) → convNest Ds ≠ []
  | [], _ => by simp [convNest]
  | D :: Ds, h => by
    have hD : D ≠ [] := h D List.mem_cons_self
    have htail : ∀ E ∈ Ds, E ≠ [] := fun E hE => h E (List.mem_cons_of_mem _ hE)
    have hn := convNest_ne_nil Ds htail
    have hl := conv_length D (convNest Ds) hD hn
    intro he
    change conv D (convNest Ds) = [] at he
    rw [he] at hl
    have hpos := list_length_pos hD
    have hnpos := list_length_pos hn
    have hgt : 1 < D.length + (convNest Ds).length := by omega
    have hsub := Nat.sub_pos_of_lt hgt
    exact (Nat.ne_of_gt hsub) hl.symm

theorem convNest_length : ∀ (Ds : List (List Nat)), (∀ D ∈ Ds, D ≠ []) →
    (convNest Ds).length = (Ds.map (fun D => D.length - 1)).sum + 1
  | [], _ => rfl
  | D :: Ds, h => by
    have hD : D ≠ [] := h D List.mem_cons_self
    have htail : ∀ E ∈ Ds, E ≠ [] := fun E hE => h E (List.mem_cons_of_mem _ hE)
    have hn := convNest_ne_nil Ds htail
    rw [convNest, conv_length D (convNest Ds) hD hn, convNest_length Ds htail]
    have hlen : 0 < D.length := list_length_pos hD
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ## Groups of equally sized blocks -/

/-- Every product of a list of banks: one element of each. -/
-- `prods`, `Forall2` and `enc_mem_prods` are `PackedConv`'s.

theorem mem_prods {banks : List (List Nat)} {q : Nat} (hq : q ∈ prods banks) :
    ∃ qs, Forall2 (fun b q => q ∈ b) banks qs ∧ qs.prod = q := by
  induction banks generalizing q with
  | nil =>
    simp only [prods, List.mem_singleton] at hq
    exact ⟨[], Forall2.nil, hq.symm⟩
  | cons b bs ih =>
    rcases List.mem_flatMap.mp hq with ⟨x, hx, hy⟩
    rcases List.mem_map.mp hy with ⟨z, hz, hez⟩
    obtain ⟨qs, hqs, rfl⟩ := ih hz
    exact ⟨x :: qs, Forall2.cons hx hqs, by simp only [List.prod_cons, hez]⟩

/-- Groups of equal block sizes: multiplicity and their common bank. -/
abbrev JointGroups := List (Nat × List Nat)

/-- The product banks of the individual groups. -/
def groupProducts (groups : JointGroups) : List (List Nat) :=
  groups.map fun (count, bank) => prods (List.replicate count bank)

/-- Products of one product from every group. -/
def prodsByGroups (groups : JointGroups) : List Nat := prods (groupProducts groups)

/-- The ungrouped banks. -/
def flatGroups (groups : JointGroups) : List (List Nat) :=
  groups.flatMap fun (count, bank) => List.replicate count bank

theorem forall2_prod_one : ∀ {banks : List (List Nat)} {xs : List Nat},
    Forall2 (fun b q => q ∈ b) banks xs → (∀ b ∈ banks, b = [1]) → xs.prod = 1
  | [], [], Forall2.nil, _ => rfl
  | b :: bs, q :: qs, Forall2.cons hb hrest, h => by
    simp only [List.prod_cons]
    have hb1 : q = 1 := by
      have hb' := h b List.mem_cons_self
      rw [hb'] at hb
      simpa using hb
    rw [hb1, forall2_prod_one hrest (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem mem_prods_append {q : Nat} (As Bs : List (List Nat)) (hq : q ∈ prods (As ++ Bs)) :
    ∃ a ∈ prods As, ∃ b ∈ prods Bs, a * b = q := by
  induction As generalizing q with
  | nil => exact ⟨1, by simp [prods], q, hq, by simp⟩
  | cons x As ih =>
    rcases List.mem_flatMap.mp hq with ⟨u, hu, hq⟩
    rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := ih hv
    refine ⟨u * a, List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨a, ha, rfl⟩⟩,
      b, hb, by simp [Nat.mul_assoc]⟩

theorem mem_prods_append_ones {q : Nat} {As Bs : List (List Nat)}
    (hq : q ∈ prods (As ++ Bs)) (h : ∀ b ∈ Bs, b = [1]) : q ∈ prods As := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prods_append As Bs hq
  obtain ⟨qs, hqs, hprod⟩ := mem_prods hb
  have hb1 : b = 1 := by rw [← hprod]; exact forall2_prod_one hqs h
  simpa [hb1] using ha

theorem mem_prodsByGroups_of_flat {groups : JointGroups} {q : Nat}
    (hq : q ∈ prods (flatGroups groups)) : q ∈ prodsByGroups groups := by
  induction groups generalizing q with
  | nil => simpa [flatGroups, prodsByGroups, groupProducts] using hq
  | cons gb gs ih =>
    rcases gb with ⟨count, bank⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prods_append _ _ hq
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, ih hb, rfl⟩⟩

theorem forall2_replicate_of_mem (count : Nat) (bank ys : List Nat)
    (hlen : ys.length = count) (hmem : ∀ y ∈ ys, y ∈ bank) :
    Forall2 (fun b q => q ∈ b) (List.replicate count bank) ys := by
  induction count generalizing ys with
  | zero => cases ys with | nil => exact Forall2.nil | cons => simp at hlen
  | succ count ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      exact Forall2.cons (hmem y List.mem_cons_self)
        (ih ys (by simpa using hlen) (fun z hz => hmem z (List.mem_cons_of_mem _ hz)))

theorem forall2_replicate_mem : ∀ {count : Nat} {bank qs : List Nat} {y : Nat},
    Forall2 (fun b q => q ∈ b) (List.replicate count bank) qs → y ∈ qs → y ∈ bank
  | 0, _, _, _, Forall2.nil, h => by cases h
  | count + 1, bank, q :: qs, y, Forall2.cons hb hrest, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hb
    · exact forall2_replicate_mem hrest hy

theorem forall2_replicate_length : ∀ {count : Nat} {bank qs : List Nat},
    Forall2 (fun b q => q ∈ b) (List.replicate count bank) qs → qs.length = count
  | 0, _, _, Forall2.nil => rfl
  | count + 1, bank, q :: qs, Forall2.cons _ hrest => by
    simp only [List.length_cons, forall2_replicate_length hrest]

theorem prod_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.prod = l₂.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.prod_cons, ih]
  | swap x y l =>
    simp only [List.prod_cons]
    exact Nat.mul_left_comm y x l.prod
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every ordered selection from equal banks has a nondecreasing rearrangement. -/
theorem sorted_group {count : Nat} {bank : List Nat} {a : Nat}
    (ha : a ∈ prods (List.replicate count bank)) :
    ∃ qs, Forall2 (fun b q => q ∈ b) (List.replicate count bank) qs ∧
      qs.Pairwise (· ≤ ·) ∧ qs.prod = a := by
  obtain ⟨qs, hqs, rfl⟩ := mem_prods ha
  have hmem : ∀ y ∈ qs, y ∈ bank := fun y hy => forall2_replicate_mem hqs hy
  have hperm : (qs.mergeSort (· ≤ ·)).Perm qs := List.mergeSort_perm qs (· ≤ ·)
  have hlen : (qs.mergeSort (· ≤ ·)).length = count := by
    have hl := hperm.length_eq
    have hc := forall2_replicate_length hqs
    omega
  have hsort : (qs.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
        (fun _ _ _ h₁ h₂ => by
          simp only [decide_eq_true_eq] at h₁ h₂ ⊢
          exact Nat.le_trans h₁ h₂)
        (fun x y => by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact Nat.le_total x y) qs)
  exact ⟨qs.mergeSort (· ≤ ·), forall2_replicate_of_mem count bank _
    hlen (fun y hy => hmem y (hperm.mem_iff.mp hy)), hsort, prod_perm hperm⟩

/-! ## Sorted selections -/

/-- The choices a task still has, one per remaining block: the bank and whether the block
starts a new group of equal sizes (in which case the lower bound resets to zero). -/
abbrev Levels := List (Bool × List Nat)

/-- The choices of a group of equally sized blocks: the first block starts the group. -/
def groupLevels : Nat → List Nat → Levels
  | 0, _ => []
  | count + 1, bank => (true, bank) :: List.replicate count (false, bank)

/-- A remaining sorted selection: the remaining choices, the lower bound for the next choice
and the product so far. -/
structure JTask where
  levels : Levels
  prev : Nat
  q : Nat
  deriving DecidableEq

/-- The choices of a list of groups. -/
def levelsOf : JointGroups → Levels
  | [] => []
  | (count, bank) :: gs => groupLevels count bank ++ levelsOf gs

/-- The task before any choice. -/
def JTask.start (groups : JointGroups) : JTask := ⟨levelsOf groups, 0, 1⟩

/-- The tasks obtained by making one further choice, where one exists. -/
def JTask.branches (t : JTask) : List JTask :=
  match t.levels with
  | [] => []
  | (new, b) :: rest =>
      (b.filter fun x => decide ((if new then 0 else t.prev) ≤ x)).map fun x => ⟨rest, x, t.q * x⟩

/-- All tasks at a fixed selection depth. -/
def taskShards : Nat → JTask → List JTask
  | 0, t => [t]
  | depth + 1, t => t.branches.flatMap (taskShards depth)

/-- The full products of the remaining choices: `q` times the product of every sorted
completion. The recursion is structural, so the kernel evaluates it quickly. -/
def leavesGo : Levels → Nat → Nat → List Nat
  | [], _, q => [q]
  | (new, b) :: rest, prev, q =>
      (b.filter fun x => decide ((if new then 0 else prev) ≤ x)).flatMap fun x =>
        leavesGo rest x (q * x)

/-- The full products below a task. -/
def JTask.leaves (t : JTask) : List Nat := leavesGo t.levels t.prev t.q

/-- The leaves of a task with a remaining choice are the leaves of its branches. -/
theorem leaves_branches {t : JTask} (h : t.levels ≠ []) :
    t.leaves = t.branches.flatMap JTask.leaves := by
  cases t with
  | mk levels prev q =>
    cases levels with
    | nil => exact absurd rfl h
    | cons l rest => simp only [JTask.leaves, JTask.branches, leavesGo, List.flatMap_map]

theorem levelsOf_length : ∀ (gs : JointGroups), (levelsOf gs).length = (gs.map Prod.fst).sum
  | [] => rfl
  | (count, bank) :: gs => by
    simp only [levelsOf, List.length_append, List.map_cons, List.sum_cons, levelsOf_length gs]
    cases count with
    | zero => rfl
    | succ count => simp [groupLevels, List.length_replicate]

/-- Every branch of a task drops the first remaining choice. -/
theorem branches_levels {t : JTask} {b : JTask} (hb : b ∈ t.branches) :
    ∃ l rest, t.levels = l :: rest ∧ b.levels = rest := by
  cases t with
  | mk levels prev q =>
    cases levels with
    | nil => simp [JTask.branches] at hb
    | cons l rest =>
      simp only [JTask.branches, List.mem_map] at hb
      obtain ⟨x, _, rfl⟩ := hb
      exact ⟨l, rest, rfl, rfl⟩

/-- A task at a depth has consumed exactly `depth` choices. -/
theorem taskShards_levels : ∀ (depth : Nat) (t s : JTask), s ∈ taskShards depth t →
    s.levels.length + depth = t.levels.length
  | 0, t, s, hs => by
    simp only [taskShards, List.mem_singleton] at hs
    subst hs
    rfl
  | depth + 1, t, s, hs => by
    obtain ⟨b, hb, hs'⟩ := List.mem_flatMap.mp hs
    obtain ⟨l, rest, htl, hrest⟩ := branches_levels hb
    have h := taskShards_levels depth b s hs'
    rw [hrest] at h
    rw [htl]
    simp only [List.length_cons] at h ⊢
    omega

/-- Pointwise equal functions give equal flat maps. -/
theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The leaves of a task are the leaves of the tasks at any depth up to its number of
remaining choices. -/
theorem leaves_taskShards : ∀ (depth : Nat) (t : JTask), depth ≤ t.levels.length →
    t.leaves = (taskShards depth t).flatMap JTask.leaves
  | 0, t, _ => by simp [taskShards]
  | depth + 1, t, hle => by
    have hne : t.levels ≠ [] := by
      intro h
      rw [h] at hle
      simp at hle
    rw [leaves_branches hne, taskShards, List.flatMap_assoc]
    apply flatMap_congr
    intro b hb
    cases b with
    | mk levels prev q =>
      obtain ⟨l, rest, htl, hrest⟩ := branches_levels hb
      subst hrest
      rw [htl] at hle
      simp only [List.length_cons] at hle
      exact leaves_taskShards depth ⟨levels, prev, q⟩ (by show depth ≤ levels.length; omega)

/-- Kernel check of one task: every leaf below it meets the window bounds `bounds`, one per
window `r < bounds.length`. `Rs` holds the packed reversed weights of the windows. -/
def taskOK (w : Nat) (Rs bounds : List Nat) (t : JTask) : Bool :=
  t.leaves.all fun q =>
    (List.range bounds.length).all fun r => Nat.ble (winP w (Rs.getD r 0) q) (bounds.getD r 0)

/-- **Shards.** A bound checked on the leaves of every task at a fixed depth up to the number of
remaining choices holds for every leaf of the task. -/
theorem taskOK_of_shards (w : Nat) (Rs bounds : List Nat) (depth : Nat) (t : JTask)
    (hle : depth ≤ t.levels.length)
    (h : ∀ s ∈ taskShards depth t, taskOK w Rs bounds s = true) : taskOK w Rs bounds t = true := by
  rw [taskOK, leaves_taskShards depth t hle, List.all_eq_true]
  intro q hq
  obtain ⟨s, hs, hq'⟩ := List.mem_flatMap.mp hq
  exact List.all_eq_true.mp (h s hs) q hq'

/-- What a passing task check says about one of its leaves. -/
theorem taskOK_le (w : Nat) {Rs bounds : List Nat} {t : JTask} {q : Nat}
    (h : taskOK w Rs bounds t = true) (hq : q ∈ t.leaves) (r : Nat) (hr : r < bounds.length) :
    winP w (Rs.getD r 0) q ≤ bounds.getD r 0 := by
  have h1 := List.all_eq_true.mp h q hq
  have h2 := List.all_eq_true.mp h1 r (List.mem_range.mpr hr)
  exact of_decide_eq_true h2

/-- A list whose chunks of `G` consecutive entries all satisfy `f` satisfies `f`. -/
theorem all_of_chunks {α : Type} (f : α → Bool) (G K : Nat) : ∀ {L : List α}, L.length ≤ G * K →
    (∀ j < K, ((L.drop (G * j)).take G).all f = true) → L.all f = true := by
  induction K with
  | zero =>
    intro L hlen _
    have : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst this
    rfl
  | succ K ih =>
    intro L hlen h
    have h0 : (L.take G).all f = true := by
      have := h 0 (Nat.zero_lt_succ _)
      simpa only [Nat.mul_zero, List.drop_zero, Nat.zero_add] using this
    have hrest : (L.drop G).all f = true := by
      have hl : (L.drop G).length ≤ G * K := by
        simp only [List.length_drop]
        have hsucc : L.length ≤ G * K + G := by rw [← Nat.mul_succ]; exact hlen
        omega
      apply ih hl
      intro j hj
      have := h (j + 1) (Nat.succ_lt_succ_iff.mpr hj)
      rw [Nat.mul_succ] at this
      rw [List.drop_drop]
      simpa only [Nat.add_comm, List.take_take, Nat.min_eq_right (Nat.zero_le _)] using this
    rw [← List.take_append_drop (l := L) (i := G), List.all_append, h0, hrest, Bool.true_and]

/-- A selection for the remaining choices: one bank element per level, nondecreasing within a
group and at least the lower bound where a group continues. -/
def Sel : Levels → Nat → List Nat → Prop
  | [], _, [] => True
  | (new, b) :: rest, prev, x :: xs => x ∈ b ∧ (if new then 0 else prev) ≤ x ∧ Sel rest x xs
  | _, _, _ => False

/-- **Coverage of the remaining choices.** Every selection is among the products. -/
theorem leavesGo_mem : ∀ (levels : Levels) (prev q : Nat) (xs : List Nat),
    Sel levels prev xs → q * xs.prod ∈ leavesGo levels prev q
  | [], _, q, [], _ => by simp [leavesGo]
  | [], prev, q, x :: xs, h => by simp [Sel] at h
  | (new, b) :: rest, prev, q, [], h => by simp [Sel] at h
  | (new, b) :: rest, prev, q, x :: xs, h => by
    simp only [Sel] at h
    obtain ⟨hx, hprev, hs⟩ := h
    simp only [leavesGo]
    have hfilter : x ∈ b.filter fun x => decide ((if new then 0 else prev) ≤ x) := by
      simp only [List.mem_filter, hx, decide_eq_true hprev, and_self]
    have ih := leavesGo_mem rest x (q * x) xs hs
    have hmem : (q * x) * xs.prod ∈
        (b.filter fun x => decide ((if new then 0 else prev) ≤ x)).flatMap fun x =>
          leavesGo rest x (q * x) :=
      List.mem_flatMap.mpr ⟨x, hfilter, ih⟩
    simpa only [List.prod_cons, Nat.mul_assoc] using hmem

/-- The first choice of a group ignores the lower bound. -/
theorem sel_head_new {l : Bool × List Nat} {rest : Levels} {prev prev' : Nat} {xs : List Nat}
    (hl : l.1 = true) (h : Sel (l :: rest) prev xs) : Sel (l :: rest) prev' xs := by
  cases xs with
  | nil => exact h
  | cons x xs =>
    simp only [Sel, hl, ite_true] at h ⊢
    exact h

/-- Every group of a list of groups starts with a choice that ignores the lower bound. -/
theorem levelsOf_new : ∀ (gs : JointGroups) (l : Bool × List Nat) (rest : Levels),
    levelsOf gs = l :: rest → l.1 = true
  | [], l, rest, h => by simp [levelsOf] at h
  | (count, bank) :: gs, l, rest, h => by
    simp only [levelsOf] at h
    cases count with
    | zero =>
      rw [groupLevels] at h
      exact levelsOf_new gs l rest h
    | succ count =>
      rw [groupLevels, List.cons_append] at h
      simp only [List.cons.injEq] at h
      rw [← h.1]

/-- A sorted selection of a group followed by a selection of the later groups is a selection
for the group's choices followed by theirs. -/
theorem sel_levelsOf : ∀ (groups : JointGroups) (as : List Nat),
    Forall2 (fun b a => a ∈ b) (groupProducts groups) as →
    ∃ xs, Sel (levelsOf groups) 0 xs ∧ xs.prod = as.prod := by
  intro groups
  induction groups with
  | nil =>
    intro as h
    cases h
    exact ⟨[], trivial, rfl⟩
  | cons g gs ih =>
    rcases g with ⟨count, bank⟩
    intro as h
    cases as with
    | nil => cases h
    | cons a as =>
      cases h with
      | cons ha hrest =>
        obtain ⟨rs, hmem, hsorted, hprod⟩ := sorted_group ha
        obtain ⟨xs, hsel, hxs⟩ := ih as hrest
        have hlen : rs.length = count := forall2_replicate_length hmem
        cases count with
        | zero =>
          have hrs : rs = [] := List.eq_nil_of_length_eq_zero hlen
          subst hrs
          refine ⟨xs, ?_, ?_⟩
          · simpa only [levelsOf, groupLevels, List.nil_append] using hsel
          · calc
              xs.prod = as.prod := hxs
              _ = a * as.prod := by rw [← hprod]; simp
        | succ count =>
          -- the later groups start afresh
          have hstart : ∀ prev, Sel (levelsOf gs) 0 xs → Sel (levelsOf gs) prev xs := by
            intro prev h0
            cases hlv : levelsOf gs with
            | nil =>
              rw [hlv] at h0
              cases xs with
              | nil => exact h0
              | cons x xs => exact absurd h0 (by simp [Sel])
            | cons l rest =>
              rw [hlv] at h0
              exact sel_head_new (levelsOf_new gs l rest hlv) h0
          -- the remaining `count` choices of the group
          have hgroup : ∀ (count : Nat) (rs0 : List Nat),
              rs0.length = count → Forall2 (fun b q => q ∈ b) (List.replicate count bank) rs0 →
              rs0.Pairwise (· ≤ ·) → ∀ r, r ≤ rs0.head?.getD r →
              Sel (List.replicate count (false, bank) ++ levelsOf gs) r (rs0 ++ xs) := by
            intro count
            induction count with
            | zero =>
              intro rs0 hlen0 _ _ r _
              have : rs0 = [] := List.eq_nil_of_length_eq_zero hlen0
              subst this
              show Sel (levelsOf gs) r xs
              exact hstart r hsel
            | succ count ih =>
              intro rs0 hlen0 hmem0 hsort0 r hr
              cases rs0 with
              | nil => simp at hlen0
              | cons r0 rs0 =>
                have hmem' : r0 ∈ bank := by
                  cases hmem0 with
                  | cons hb _ => exact hb
                have hrest' : Forall2 (fun b q => q ∈ b) (List.replicate count bank) rs0 := by
                  cases hmem0 with
                  | cons _ hr' => exact hr'
                have hsort' : rs0.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort0).2
                have hlen' : rs0.length = count := by simpa using hlen0
                have hr0 : r ≤ r0 := by simpa using hr
                have hnext : ∀ y ∈ rs0, r0 ≤ y := (List.pairwise_cons.mp hsort0).1
                show Sel ((false, bank) :: (List.replicate count (false, bank) ++ levelsOf gs)) r
                  (r0 :: (rs0 ++ xs))
                exact ⟨hmem', hr0, ih rs0 hlen' hrest' hsort' r0 (by
                  cases rs0 with
                  | nil => exact Nat.le_refl _
                  | cons y ys => simpa using hnext y List.mem_cons_self)⟩
          obtain hsel' : Sel (groupLevels (count + 1) bank ++ levelsOf gs) 0 (rs ++ xs) := by
            cases rs with
            | nil => simp at hlen
            | cons r rs =>
              have hmem' : r ∈ bank := by
                cases hmem with
                | cons hb _ => exact hb
              have hrest' : Forall2 (fun b q => q ∈ b) (List.replicate count bank) rs := by
                cases hmem with
                | cons _ hr' => exact hr'
              have hlen' : rs.length = count := by simpa using hlen
              have hsort' : rs.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsorted).2
              show Sel ((true, bank) :: (List.replicate count (false, bank) ++ levelsOf gs)) 0
                (r :: (rs ++ xs))
              have hr0 : r ≤ rs.head?.getD r := by
                cases rs with
                | nil => exact Nat.le_refl _
                | cons y ys => simpa using (List.pairwise_cons.mp hsorted).1 y List.mem_cons_self
              exact ⟨hmem', Nat.zero_le _, hgroup count rs hlen' hrest' hsort' r hr0⟩
          refine ⟨rs ++ xs, ?_, ?_⟩
          · simpa only [levelsOf, groupLevels] using hsel'
          · simp only [List.prod_cons, List.prod_append, hprod, hxs]

/-- **Coverage.** Every product of one bank element per block is a leaf of the initial task. -/
theorem mem_leaves_start {groups : JointGroups} {q : Nat} (hq : q ∈ prodsByGroups groups) :
    q ∈ (JTask.start groups).leaves := by
  obtain ⟨as, hAs, hprod⟩ := mem_prods hq
  obtain ⟨xs, hsel, hxs⟩ := sel_levelsOf groups as hAs
  have h := leavesGo_mem (levelsOf groups) 0 1 xs hsel
  simp only [Nat.one_mul, hxs, hprod] at h
  exact h

end TokushigeJoint

#print axioms TokushigeJoint.corr_enc
#print axioms TokushigeJoint.corrP_winW_enc
#print axioms TokushigeJoint.winP_enc
#print axioms TokushigeJoint.leaves_branches
#print axioms TokushigeJoint.leaves_taskShards
#print axioms TokushigeJoint.taskOK_of_shards
#print axioms TokushigeJoint.taskOK_le
#print axioms TokushigeJoint.all_of_chunks
#print axioms TokushigeJoint.leavesGo_mem
#print axioms TokushigeJoint.sel_levelsOf
#print axioms TokushigeJoint.mem_leaves_start
