import Mathproofs.Combinatorics.TernaryContingencyNumeric
import Mathproofs.Combinatorics.TernaryPackedConvolution

/-!
# Agreement distributions of one block

Fix a block of `p` coordinates, a *tested histogram* `m` (symbol counts summing to `p`) and
a block centre `c` with symbol counts `h`. Entry `k` of `distL m h` counts the block words
`u` with symbol counts `m` that agree with `c` in exactly `k` places (`distL_getD`). The
count depends on `c` only through `h`, because it is a sum over the 3-by-3 contingency
tables of `c` and `u` (`numeric_count_contingency_event`, from `TernaryContingencyNumeric`).

`distP B m h` computes `enc B (distL m h)` directly (`distP_eq`). It sums over the first two
rows of the table only: the third row is determined by the column sums `m`.

A *bank* for `m` is a list of packed numbers that contains `distP B m h` for every `h` and
whose elements all pack distributions of total mass `τ` (`BankFor`). `bankRowOK` and
`validOK` are the kernel checks for the two halves.
-/

namespace BlockDist
open TernaryCover TernaryContingency TernaryNumericRows PackedConv
open ExactPairConvolution (dot weighted)
open HammingCover (sumTo sumTo_congr sumTo_zero sumTo_add)

/-- Agreements between a block centre `c` and a block word `u`. -/
def agreeW (c u : Word) : Nat := pairMass (fun s d => bit (decide (s = d))) c u

theorem agreeW_le : ∀ (c u : Word), agreeW c u ≤ c.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | x :: xs, y :: ys => by
    have := agreeW_le xs ys
    have hb : bit (decide (x = y)) ≤ 1 := by cases decide (x = y) <;> decide
    simp only [agreeW, pairMass, List.length_cons] at this ⊢
    omega

/-- Contingency tables with column sums `m` and diagonal sum `k`. -/
def tableEvent (m : ColorCounts) (k : Nat) (t : CellCounts) : Bool :=
  decide ((t.1.1 + t.2.1.1 + t.2.2.1 = m.1 ∧ t.1.2.1 + t.2.1.2.1 + t.2.2.2.1 = m.2.1 ∧
    t.1.2.2 + t.2.1.2.2 + t.2.2.2.2 = m.2.2) ∧ t.1.1 + t.2.1.2.1 + t.2.2.2.2 = k)

theorem agreeW_table (c u : Word) :
    agreeW c u = table c u .a .a + table c u .b .b + table c u .c .c := by
  unfold agreeW
  rw [pair_mass_table]
  simp [bit]

theorem tableEvent_cellCounts (m : ColorCounts) (k : Nat) (c u : Word)
    (h : c.length = u.length) :
    tableEvent m k (cellCounts c u) = (decide (wordCounts u = m) && decide (agreeW c u = k)) := by
  have ha := tested_color_marginal c u .a h
  have hb := tested_color_marginal c u .b h
  have hc := tested_color_marginal c u .c h
  have hd := agreeW_table c u
  rcases m with ⟨m1, m2, m3⟩
  apply Bool.eq_iff_iff.mpr
  simp only [tableEvent, cellCounts, wordCounts, Bool.and_eq_true, decide_eq_true_eq,
    Prod.mk.injEq]
  simp only [table] at ha hb hc hd
  rw [hd, ha, hb, hc]
  exact decide_eq_true_iff

theorem count_congr_mem {α : Type} {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → count p xs = count q xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [count, h x List.mem_cons_self,
      count_congr_mem (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Block words with symbol counts `m` and `k` agreements with `c`, as a table count. -/
theorem count_block (m : ColorCounts) (k : Nat) (c : Word) :
    count (fun u => decide (wordCounts u = m) && decide (agreeW c u = k)) (words c.length) =
      numericTableProducts (tally .a c) (tally .b c) (tally .c c) (tableEvent m k) := by
  rw [← numeric_count_contingency_event]
  apply count_congr_mem
  intro u hu
  rw [tableEvent_cellCounts m k c u ((mem_words_iff_length u _).mp hu).symm]

/-- The agreement distribution of a block: entry `k` counts block words with symbol counts
`m` and `k` agreements with a block centre of symbol counts `h`. -/
def distL (m h : ColorCounts) : List Nat :=
  (List.range (h.1 + h.2.1 + h.2.2 + 1)).map fun k =>
    numericTableProducts h.1 h.2.1 h.2.2 (tableEvent m k)

theorem distL_length (m h : ColorCounts) : (distL m h).length = h.1 + h.2.1 + h.2.2 + 1 := by
  simp [distL]

theorem count_block_zero (m : ColorCounts) (c : Word) (k : Nat) (hk : c.length < k) :
    count (fun u => decide (wordCounts u = m) && decide (agreeW c u = k)) (words c.length) = 0 := by
  rw [count_congr_mem (q := fun _ => false)]
  · exact count_false _
  · intro u _
    have := agreeW_le c u
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact Or.inr (by omega)

theorem distL_getD (m : ColorCounts) (c : Word) (k : Nat) :
    (distL m (wordCounts c)).getD k 0 =
      count (fun u => decide (wordCounts u = m) && decide (agreeW c u = k)) (words c.length) := by
  have ht := wordCounts_total c
  by_cases hk : k ≤ c.length
  · rw [count_block]
    simp only [distL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
      (show k < (wordCounts c).1 + (wordCounts c).2.1 + (wordCounts c).2.2 + 1 by omega),
      Option.map_some, Option.getD_some]
    rfl
  · rw [count_block_zero m c k (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by rw [distL_length]; omega)]
    rfl

/-- The whole distribution of a block centre `c`, entry by entry. -/
theorem distL_wordCounts (m : ColorCounts) (c : Word) :
    distL m (wordCounts c) = (List.range (c.length + 1)).map fun k =>
      count (fun u => decide (wordCounts u = m) && decide (agreeW c u = k)) (words c.length) := by
  unfold distL
  rw [wordCounts_total]
  congr 1
  funext k
  rw [count_block]
  rfl

/-! ## The total mass of a block distribution -/

theorem sumTo_bit_eq (P : Bool) (d : Nat) (h : Nat → Nat) : ∀ N, d < N →
    sumTo (fun k => bit (P && decide (d = k)) * h k) N = bit P * h d
  | 0, hd => absurd hd (Nat.not_lt_zero _)
  | N + 1, hd => by
    rw [sumTo]
    by_cases hdN : d = N
    · subst hdN
      have hz : sumTo (fun k => bit (P && decide (d = k)) * h k) d = 0 := by
        rw [sumTo_congr _ (fun _ => 0) d (fun k hk => by
          simp [show d ≠ k by omega, bit])]
        exact sumTo_zero d
      rw [hz]
      simp
    · rw [sumTo_bit_eq P d h N (by omega)]
      simp [hdN, bit]

/-- Group a weighted sum over words by the value of a statistic. -/
theorem weighted_regroup {α : Type} (p : α → Bool) (f : α → Nat) (g : Nat → Nat) (N : Nat) :
    ∀ L : List α, (∀ u ∈ L, f u < N) →
      weighted (fun u => bit (p u) * g (f u)) L =
        sumTo (fun k => count (fun u => p u && decide (f u = k)) L * g k) N
  | [], _ => by
    simp only [weighted, count, Nat.zero_mul]
    exact (sumTo_zero N).symm
  | u :: L, h => by
    simp only [weighted, count, Nat.add_mul]
    rw [sumTo_add, ← weighted_regroup p f g N L (fun v hv => h v (List.mem_cons_of_mem _ hv)),
      sumTo_bit_eq (p u) (f u) g N (h u List.mem_cons_self)]

theorem count_eq_weighted {α : Type} (p : α → Bool) : ∀ L : List α,
    count p L = weighted (fun u => bit (p u) * 1) L
  | [] => rfl
  | u :: L => by
    simp only [count, weighted, Nat.mul_one, count_eq_weighted p L]

theorem sumTo_count_split {α : Type} (p : α → Bool) (f : α → Nat) (N : Nat) (L : List α)
    (hf : ∀ u ∈ L, f u < N) :
    sumTo (fun k => count (fun u => p u && decide (f u = k)) L) N = count p L := by
  rw [count_eq_weighted, weighted_regroup p f (fun _ => 1) N L hf]
  simp only [Nat.mul_one]

theorem sum_map_range (f : Nat → Nat) : ∀ N, ((List.range N).map f).sum = sumTo f N
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f N]
    simp [sumTo]

/-- A word with prescribed symbol counts. -/
def wordOf (h : ColorCounts) : Word :=
  List.replicate h.1 .a ++ List.replicate h.2.1 .b ++ List.replicate h.2.2 .c

theorem tally_replicate (s d : Symbol) : ∀ k,
    tally s (List.replicate k d) = bit (decide (d = s)) * k
  | 0 => rfl
  | k + 1 => by
    have ih := tally_replicate s d k
    simp only [tally, List.replicate_succ, count] at ih ⊢
    rw [ih, Nat.mul_succ]
    omega

theorem tally_append (s : Symbol) (u v : Word) : tally s (u ++ v) = tally s u + tally s v :=
  count_append _ u v

theorem wordCounts_wordOf (h : ColorCounts) : wordCounts (wordOf h) = h := by
  obtain ⟨x, y, z⟩ := h
  simp only [wordOf, wordCounts, tally_append, tally_replicate]
  simp [bit]

theorem length_wordOf (h : ColorCounts) : (wordOf h).length = h.1 + h.2.1 + h.2.2 := by
  simp only [wordOf, List.length_append, List.length_replicate]

/-- **Block mass.** The entries of `distL m h` add up to the number of block words with
symbol counts `m`. -/
theorem distL_sum (m h : ColorCounts) :
    (distL m h).sum = TernaryMultinomial.multinomial (h.1 + h.2.1 + h.2.2) m.1 m.2.1 m.2.2 := by
  have e := distL_wordCounts m (wordOf h)
  rw [wordCounts_wordOf, length_wordOf] at e
  rw [e, sum_map_range, sumTo_count_split (fun u => decide (wordCounts u = m)) (agreeW (wordOf h))
    _ _ (fun u _ => by
      have := agreeW_le (wordOf h) u
      rw [length_wordOf] at this
      omega),
    ← TernaryMultinomial.exact_multinomial, ← count_eq_exact, count_map]

/-! ## The packed evaluator -/

/-- The third row of the table is forced: `z = m - x - y`, which must be a composition of
the third centre count. The weight is its multinomial times `B ^ (diagonal)`. -/
def pickZ (B : Nat) (m h x y : ColorCounts) : Nat :=
  if x.1 + y.1 ≤ m.1 ∧ x.2.1 + y.2.1 ≤ m.2.1 ∧ x.2.2 + y.2.2 ≤ m.2.2 ∧
      (m.1 - x.1 - y.1) + (m.2.1 - x.2.1 - y.2.1) + (m.2.2 - x.2.2 - y.2.2) = h.2.2 then
    TernaryMultinomial.multinomial h.2.2 (m.1 - x.1 - y.1) (m.2.1 - x.2.1 - y.2.1)
        (m.2.2 - x.2.2 - y.2.2) *
      B ^ (x.1 + y.2.1 + (m.2.2 - x.2.2 - y.2.2))
  else 0

/-- `enc B (distL m h)`, summing over the first two rows of the table. -/
def distP (B : Nat) (m h : ColorCounts) : Nat :=
  dot (numericHistogram h.1) fun x => dot (numericHistogram h.2.1) fun y => pickZ B m h x y

theorem dot_add {α : Type} (H : ExactPairConvolution.Histogram α) (f g : α → Nat) :
    dot H (fun x => f x + g x) = dot H f + dot H g := by
  induction H with
  | nil => rfl
  | cons r H ih =>
    simp only [dot, ih, Nat.mul_add]
    omega

theorem dot_mul_right {α : Type} (H : ExactPairConvolution.Histogram α) (f : α → Nat) (c : Nat) :
    dot H (fun x => f x * c) = dot H f * c := by
  induction H with
  | nil => simp [dot]
  | cons r H ih => simp only [dot, ih, Nat.add_mul, Nat.mul_assoc]

theorem dot_zero {α : Type} (H : ExactPairConvolution.Histogram α) : dot H (fun _ => 0) = 0 := by
  induction H with
  | nil => rfl
  | cons r H ih => simp [dot, ih]

theorem dot_sumTo {α : Type} (H : ExactPairConvolution.Histogram α) (f : Nat → α → Nat) :
    ∀ N, dot H (fun x => sumTo (fun k => f k x) N) = sumTo (fun k => dot H (f k)) N
  | 0 => by simp only [sumTo]; exact dot_zero H
  | N + 1 => by simp only [sumTo]; rw [dot_add, dot_sumTo H f N]

theorem dot_map_congr {α : Type} (L : List α) (μ : α → Nat) {f g : α → Nat}
    (h : ∀ z ∈ L, f z = g z) : dot (L.map fun z => (z, μ z)) f = dot (L.map fun z => (z, μ z)) g := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    simp only [List.map_cons, dot, h z List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem dot_pick {α : Type} [DecidableEq α] (L : List α) (μ : α → Nat) (z0 : α) (v : Nat)
    (hL : L.Nodup) :
    dot (L.map fun z => (z, μ z)) (fun z => if z = z0 then v else 0) =
      if z0 ∈ L then μ z0 * v else 0 := by
  induction L with
  | nil => simp [dot]
  | cons z L ih =>
    have hz : z ∉ L := (List.nodup_cons.mp hL).1
    rw [List.map_cons, dot, ih (List.nodup_cons.mp hL).2]
    by_cases h : z = z0
    · subst h
      simp [hz]
    · have h' : z0 ≠ z := fun e => h e.symm
      simp [h, h']

theorem sumTo_bit_pow (P : Prop) [Decidable P] (d B : Nat) :
    ∀ N, sumTo (fun k => bit (decide (P ∧ d = k)) * B ^ k) N = if P ∧ d < N then B ^ d else 0
  | 0 => by simp [sumTo]
  | N + 1 => by
    rw [sumTo, sumTo_bit_pow P d B N]
    by_cases hP : P
    · by_cases hd : d = N
      · subst hd
        simp [hP, bit]
      · by_cases hlt : d < N
        · simp [hP, hd, hlt, bit, show d < N + 1 by omega]
        · simp [hP, hd, hlt, bit, show ¬ d < N + 1 by omega]
    · simp [hP, bit]

theorem enc_append (B : Nat) : ∀ A C : List Nat, enc B (A ++ C) = enc B A + B ^ A.length * enc B C
  | [], C => by simp [enc]
  | a :: A, C => by
    simp only [List.cons_append, enc, enc_append B A C, List.length_cons, Nat.pow_succ,
      Nat.mul_add, Nat.add_assoc]
    rw [Nat.mul_comm (B ^ A.length) B, Nat.mul_assoc]

theorem enc_range (B : Nat) (f : Nat → Nat) :
    ∀ N, enc B ((List.range N).map f) = sumTo (fun k => f k * B ^ k) N
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.map_append, enc_append, enc_range B f N, sumTo]
    simp [enc, Nat.mul_comm]

/-- The third row collapses. -/
theorem dot_third (B : Nat) (m h x y : ColorCounts) (N : Nat) (hN : x.1 + y.2.1 + h.2.2 < N) :
    dot (numericHistogram h.2.2) (fun z => sumTo (fun k => bit (tableEvent m k (x, y, z)) * B ^ k) N) =
      pickZ B m h x y := by
  rcases m with ⟨m1, m2, m3⟩
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  dsimp only at hN
  unfold numericHistogram
  let z0 : ColorCounts := (m1 - x1 - y1, m2 - x2 - y2, m3 - x3 - y3)
  let ok : Prop := x1 + y1 ≤ m1 ∧ x2 + y2 ≤ m2 ∧ x3 + y3 ≤ m3
  rw [dot_map_congr (simplex h.2.2) _ (g := fun z => if z = z0 then
      (if ok then B ^ (x1 + y2 + z0.2.2) else 0) else 0)]
  · rw [dot_pick _ _ z0 _ (simplex_nodup _)]
    unfold pickZ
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
    simp only [tableEvent]
    rw [sumTo_bit_pow]
    by_cases hc : (x1 + y1 + z1 = m1 ∧ x2 + y2 + z2 = m2 ∧ x3 + y3 + z3 = m3)
    · have he : (z1, z2, z3) = z0 := by
        simp only [z0, Prod.mk.injEq]
        omega
      have hok : ok := by simp only [ok]; omega
      rw [ite_eq_left ⟨hc, by omega⟩, ite_eq_left he, ite_eq_left hok, ← he]
    · rw [ite_eq_right (fun h => hc h.1)]
      by_cases he : (z1, z2, z3) = z0
      · rw [ite_eq_left he]
        simp only [z0, Prod.mk.injEq] at he
        rw [ite_eq_right (by simp only [ok]; omega)]
      · rw [ite_eq_right he]

theorem distP_eq (B : Nat) (m h : ColorCounts) : distP B m h = enc B (distL m h) := by
  unfold distL
  rw [enc_range]
  unfold numericTableProducts
  simp only [← dot_mul_right]
  rw [← dot_sumTo]
  unfold distP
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
  exact (dot_third B m h (x1, x2, x3) (y1, y2, y3) _ (by dsimp only; omega)).symm

/-! ## Banks -/

/-- Base-`B` digits, `len` of them. -/
def digitsOf (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | len + 1, x => x % B :: digitsOf B len (x / B)

/-- Kernel check that `x` packs a distribution of total mass `τ`. -/
def validOK (B τ len x : Nat) : Bool :=
  decide (enc B (digitsOf B len x) = x) && decide ((digitsOf B len x).sum = τ)

theorem valid_of_validOK {B τ len x : Nat} (h : validOK B τ len x = true) : Valid B τ x := by
  simp only [validOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨digitsOf B len x, h.1.symm, h.2⟩

/-- `bank` contains the packed distribution of every block centre histogram, and each of its
elements packs a distribution of total mass `τ`. -/
def BankFor (B : Nat) (m : ColorCounts) (τ : Nat) (bank : List Nat) : Prop :=
  (∀ h ∈ simplex (m.1 + m.2.1 + m.2.2), distP B m h ∈ bank) ∧ ∀ q ∈ bank, Valid B τ q

/-- Kernel check for the centre histograms `(a, b, p - a - b)` with first count `a`. -/
def bankRowOK (B : Nat) (m : ColorCounts) (bank : List Nat) (a : Nat) : Bool :=
  (List.range (m.1 + m.2.1 + m.2.2 - a + 1)).all fun b =>
    bank.contains (distP B m (a, b, m.1 + m.2.1 + m.2.2 - a - b))

/-- Rows `0, …, a - 1` are checked. -/
def BankRowsUpTo (B : Nat) (m : ColorCounts) (bank : List Nat) (a : Nat) : Prop :=
  ∀ i, i < a → bankRowOK B m bank i = true

theorem bankRowsUpTo_zero (B : Nat) (m : ColorCounts) (bank : List Nat) :
    BankRowsUpTo B m bank 0 := fun _ h => absurd h (Nat.not_lt_zero _)

/-- Append a run of checked rows. -/
theorem bankRowsUpTo_shard {B : Nat} {m : ColorCounts} {bank : List Nat} {a k : Nat}
    (h : BankRowsUpTo B m bank a)
    (hs : (List.range k).all (fun i => bankRowOK B m bank (a + i)) = true) :
    BankRowsUpTo B m bank (a + k) := by
  intro i hi
  by_cases hia : i < a
  · exact h i hia
  · have := List.all_eq_true.mp hs (i - a) (List.mem_range.mpr (by omega))
    rwa [show a + (i - a) = i by omega] at this

theorem bankFor_of_rows {B τ : Nat} {m : ColorCounts} {bank : List Nat}
    (hrows : BankRowsUpTo B m bank (m.1 + m.2.1 + m.2.2 + 1))
    (hvalid : bank.all (validOK B τ (m.1 + m.2.1 + m.2.2 + 1)) = true) :
    BankFor B m τ bank := by
  refine ⟨?_, fun q hq => valid_of_validOK (List.all_eq_true.mp hvalid q hq)⟩
  intro h hh
  rcases h with ⟨a, b, c⟩
  have hs := (mem_simplex _ _ _ _).mp hh
  have hrow := hrows a (by omega)
  have := List.all_eq_true.mp hrow b (List.mem_range.mpr (by omega))
  rw [show m.1 + m.2.1 + m.2.2 - a - b = c by omega] at this
  exact List.elem_iff.mp this

end BlockDist

#print axioms BlockDist.distL_getD
#print axioms BlockDist.distP_eq
#print axioms BlockDist.distL_sum
#print axioms BlockDist.bankFor_of_rows
