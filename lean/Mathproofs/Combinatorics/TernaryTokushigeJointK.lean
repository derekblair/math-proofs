import Mathproofs.Combinatorics.TernaryTokushigeJointCheck
import Mathproofs.Combinatorics.TernaryTokushigeSymmetry
import Mathproofs.Combinatorics.TernaryTokushige1DEnv

/-!
# `k`-parametric two-colour joint distributions, fast bank checks, `S₃` symmetry, and DAG envelopes

This module generalizes the two-colour joint machinery of `TernaryTokushigeJoint`,
`TernaryTokushigeJointBlocks`, and `TernaryTokushigeJointCheck` to arbitrary `(k, stride, w)` with
word length `n = 3 * k + 1 < stride` and packing base `2 ^ w`:

1. **Tight `stride`-indexed joint distributions** (`diffCodeK`, `distJK`): code `stride * x + y`
   has tight degree `stride * s` (not `(stride + 1) * s`), so `k = 8` uses `stride = 26, L = 650`
   and `k = 9` uses `stride = 29, L = 812`.
2. **Fast single-pass packed accumulators & `C₃` bank invariance** (`jointDistFast`, `dist1DFast`,
   `distJK_shift`, `distL_shift`): clipped `sumSimplexClip` with `<<<` computes
   `enc (2^w) (distJK …)` and `enc (2^w) (distL …)` directly, and checking mutual inclusion with
   `allJointDists stride w s` proves BOTH membership and `JointBankValid` in one pass with no
   `(deg + 1) * tau < 2^w` ceiling.
3. **`S₃` symmetry on the first block** (`negCounts`, `badWord_negWord`, `JointBankS3ForK`):
   combining cyclic shifts (`C₃`) with colour negation (`negWord`) cuts root branching up to `6×`.
4. **Shared-DAG adjoint upper envelopes & fast BnB** (`EnvSuffixOK`, `envSuffixOK_nil`,
   `envSuffixOK_cons`, `rootBoundOK`, `EnvDAGChain`, `bnbFast`): every shared suffix `(r, suf)`
   is proved once as a Lean theorem and reused across shapes with zero redundant `envChainOK`
   re-evaluation.
5. **General coordinate-partition bridge** (`count_inJointK`, `count_total_bad_colsK`,
   `exists_good_word_joint_cols`): works on any coordinate-to-block labelling `bs : List (Fin 9)`,
   covering ordinary profiles, coalesced type blocks (`TokushigeBlocks`), and split-block
   redistributions (`TernaryTokushigeSplitBlocks`) uniformly.
-/

namespace TokushigeJointK

open TernaryCover TernaryContingency TernaryNumericRows PackedConv PackedCoeff BlockDist
open BlockProduct PackedWindows TokushigeProblem TokushigeProduct TokushigeBlocks OneCenterBudget
open TokushigeJoint TokushigeJointBlocks TokushigeJointEnv TokushigeJointCheck TokushigeSymmetry
open Tokushige1DEnv Tokushige7
open ExactPairConvolution (dot weighted weighted_congr)
open HammingCover (sumTo sumTo_congr sumTo_zero sumTo_add sumTo_swap)

/-! ## General `stride`-indexed joint difference code and distribution -/

/-- The two difference counts `(x, y)` packed as `stride * x + y`. -/
def diffCodeK (stride : Nat) (c u : Word) : Nat :=
  stride * (wordCounts (differenceWord c u)).1 + (wordCounts (differenceWord c u)).2.1

/-- Contingency tables with tested histogram `m` and `stride`-packed joint difference code `code`. -/
def jointEventK (stride : Nat) (m : ColorCounts) (code : Nat) (t : CellCounts) : Bool :=
  decide ((t.1.1 + t.2.1.1 + t.2.2.1 = m.1 ∧ t.1.2.1 + t.2.1.2.1 + t.2.2.2.1 = m.2.1 ∧
    t.1.2.2 + t.2.1.2.2 + t.2.2.2.2 = m.2.2) ∧
    stride * (t.1.1 + t.2.1.2.1 + t.2.2.2.2) + (t.1.2.1 + t.2.1.2.2 + t.2.2.1) = code)

/-- The `stride`-indexed joint difference distribution of a block, of tight length `stride * s + 1`. -/
def distJK (stride : Nat) (m h : ColorCounts) : List Nat :=
  (List.range (stride * (h.1 + h.2.1 + h.2.2) + 1)).map fun code =>
    numericTableProducts h.1 h.2.1 h.2.2 (jointEventK stride m code)

theorem distJK_length (stride : Nat) (m h : ColorCounts) :
    (distJK stride m h).length = stride * (h.1 + h.2.1 + h.2.2) + 1 := by
  simp [distJK]

/-- Tight degree bound: `stride * x + y ≤ stride * s` whenever `1 ≤ stride` and `x + y ≤ s`. -/
theorem diffCodeK_lt {stride : Nat} (hs : 1 ≤ stride) (c u : Word) (h : c.length = u.length) :
    diffCodeK stride c u < stride * c.length + 1 := by
  have ht := wordCounts_total (differenceWord c u)
  rw [difference_length c u h] at ht
  unfold diffCodeK
  have hx : (wordCounts (differenceWord c u)).1 + (wordCounts (differenceWord c u)).2.1 ≤ c.length := by
    omega
  have h1 : (stride - 1) * (wordCounts (differenceWord c u)).1 ≤ (stride - 1) * c.length :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : stride * (wordCounts (differenceWord c u)).1 =
      (stride - 1) * (wordCounts (differenceWord c u)).1 + (wordCounts (differenceWord c u)).1 := by
    cases stride with
    | zero => omega
    | succ d => simp [Nat.succ_mul]
  have h3 : stride * c.length = (stride - 1) * c.length + c.length := by
    cases stride with
    | zero => omega
    | succ d => simp [Nat.succ_mul]
  omega

theorem count_jointK (stride : Nat) (m : ColorCounts) (code : Nat) (c : Word) :
    count (fun u => decide (wordCounts u = m) && decide (diffCodeK stride c u = code))
      (words c.length) = numericTableProducts (tally .a c) (tally .b c) (tally .c c)
        (jointEventK stride m code) := by
  rcases m with ⟨m1, m2, m3⟩
  have h := numeric_count_balanced_differences c (fun w d =>
    decide (w = (m1, m2, m3) ∧ stride * d.1 + d.2.1 = code))
  unfold diffCodeK jointEventK
  rw [count_congr_mem (q := fun u => decide (wordCounts u = (m1, m2, m3) ∧
    stride * (wordCounts (differenceWord c u)).1 + (wordCounts (differenceWord c u)).2.1 = code))]
  · simpa only [columnCounts, cyclicCounts, Prod.mk.injEq] using h
  · intro u _
    exact decide_conj _ _

theorem distJK_wordCounts (stride : Nat) (m : ColorCounts) (c : Word) :
    distJK stride m (wordCounts c) = (List.range (stride * c.length + 1)).map fun code =>
      count (fun u => decide (wordCounts u = m) && decide (diffCodeK stride c u = code))
        (words c.length) := by
  unfold distJK
  rw [wordCounts_total]
  congr 1
  funext code
  rw [count_jointK]
  rfl

theorem distJK_sum {stride : Nat} (hs : 1 ≤ stride) (m h : ColorCounts) :
    (distJK stride m h).sum = TernaryMultinomial.multinomial (h.1 + h.2.1 + h.2.2) m.1 m.2.1 m.2.2 := by
  have e := distJK_wordCounts stride m (wordOf h)
  rw [wordCounts_wordOf, length_wordOf] at e
  rw [e, sum_map_range, sumTo_count_split (fun u => decide (wordCounts u = m))
    (diffCodeK stride (wordOf h)) (stride * (h.1 + h.2.1 + h.2.2) + 1)
    (words (h.1 + h.2.1 + h.2.2)) (fun u hu => by
      have hlen := (length_wordOf h).trans ((mem_words_iff_length u _).mp hu).symm
      have hlt := diffCodeK_lt hs _ _ hlen
      rwa [length_wordOf] at hlt),
    ← TernaryMultinomial.exact_multinomial, ← count_eq_exact, count_map]

/-! ## Fast clipped single-pass accumulators (`jointDistFast` and `dist1DFast`) -/

/-- Unrolled lookup table for `TernaryMultinomial.fact` (`0..28`, fallback recursive) to avoid
repeated Peano recursion inside `sumSimplexClip`. -/
def factFast : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 24 | 5 => 120 | 6 => 720 | 7 => 5040
  | 8 => 40320 | 9 => 362880 | 10 => 3628800 | 11 => 39916800 | 12 => 479001600
  | 13 => 6227020800 | 14 => 87178291200 | 15 => 1307674368000 | 16 => 20922789888000
  | 17 => 355687428096000 | 18 => 6402373705728000 | 19 => 121645100408832000
  | 20 => 2432902008176640000 | 21 => 51090942171709440000 | 22 => 1124000727777607680000
  | 23 => 25852016738884976640000 | 24 => 620448401733239439360000
  | 25 => 15511210043330985984000000 | 26 => 403291461126605635584000000
  | 27 => 10888869450418352160768000000 | 28 => 304888344611713860501504000000
  | n + 1 => (n + 1) * factFast n

theorem factFast_eq : ∀ n : Nat, factFast n = TernaryMultinomial.fact n
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => by decide
  | n + 29 => by
    show (n + 29) * factFast (n + 28) = (n + 29) * TernaryMultinomial.fact (n + 28)
    rw [factFast_eq (n + 28)]

/-- Fast multinomial coefficient using `factFast`. -/
def multFast (n a b c : Nat) : Nat := factFast n / (factFast a * factFast b * factFast c)

theorem multFast_eq {n a b c : Nat} (h : a + b + c = n) :
    multFast n a b c = TernaryMultinomial.multinomial n a b c := by
  unfold multFast TernaryMultinomial.multinomial TernaryMultinomial.denominator
  rw [ite_eq_left h, factFast_eq, factFast_eq, factFast_eq, factFast_eq, Nat.mul_assoc]

/-- Sum `multinomial n a b c * f a b c` over `(a, b, c) ∈ simplex n` clipped to `a ≤ c0, b ≤ c1, c ≤ c2`. -/
def sumSimplexClip (n c0 c1 c2 : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  sumTo (fun a =>
    let r := n - a
    sumTo (fun b =>
      let c := r - b
      if c ≤ c2 then multFast n a b c * f a b c else 0)
      (min r c1 + 1))
    (min n c0 + 1)

theorem sum_flatMap_eq_sum_map {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem dot_map_pair {α : Type} (l : List α) (g : α → Nat) (f : α → Nat) :
    dot (l.map fun h => (h, g h)) f = (l.map fun h => g h * f h).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, dot, List.sum_cons, ih]

theorem dot_numericHistogram_eq_sumTo (n : Nat) (f : ColorCounts → Nat) :
    dot (numericHistogram n) f =
      sumTo (fun a =>
        sumTo (fun b =>
          TernaryMultinomial.multinomial n a b (n - a - b) * f (a, b, n - a - b))
          (n - a + 1))
        (n + 1) := by
  unfold numericHistogram simplex
  rw [dot_map_pair, sum_flatMap_eq_sum_map, sum_map_range]
  apply sumTo_congr
  intro a _
  rw [List.map_map, sum_map_range]
  rfl

theorem dot_numericHistogram_eq_clip (n c0 c1 c2 : Nat) (f : ColorCounts → Nat)
    (hzero : ∀ a b c, a + b + c = n → (c0 < a ∨ c1 < b ∨ c2 < c) → f (a, b, c) = 0) :
    dot (numericHistogram n) f = sumSimplexClip n c0 c1 c2 (fun a b c => f (a, b, c)) := by
  rw [dot_numericHistogram_eq_sumTo]
  unfold sumSimplexClip
  have hmin0 : min n c0 + 1 ≤ n + 1 := by omega
  rw [sumTo_trim _ hmin0 (fun a ha hlt => by
    have hca : c0 < a := by omega
    have h0 : ∀ b, b < n - a + 1 →
        TernaryMultinomial.multinomial n a b (n - a - b) * f (a, b, n - a - b) = 0 := by
      intro b hb
      rw [hzero a b (n - a - b) (by omega) (Or.inl hca), Nat.mul_zero]
    rw [sumTo_congr _ (fun _ => 0) _ h0, sumTo_zero])]
  apply sumTo_congr
  intro a ha
  have hmin1 : min (n - a) c1 + 1 ≤ n - a + 1 := by omega
  rw [sumTo_trim _ hmin1 (fun b hb hlt => by
    have hcb : c1 < b := by omega
    rw [hzero a b (n - a - b) (by omega) (Or.inr (Or.inl hcb)), Nat.mul_zero])]
  apply sumTo_congr
  intro b hb
  by_cases hc : n - a - b ≤ c2
  · simp [hc, multFast_eq (by omega : a + b + (n - a - b) = n)]
  · simp only [hc, ite_false]
    rw [hzero a b (n - a - b) (by omega) (Or.inr (Or.inr (by omega))), Nat.mul_zero]

/-- Forced third-row contribution for `stride`-packed joint distribution in base `B`. -/
def jointPickZK (stride B : Nat) (m h x y : ColorCounts) : Nat :=
  if x.1 + y.1 ≤ m.1 ∧ x.2.1 + y.2.1 ≤ m.2.1 ∧ x.2.2 + y.2.2 ≤ m.2.2 ∧
      (m.1 - x.1 - y.1) + (m.2.1 - x.2.1 - y.2.1) + (m.2.2 - x.2.2 - y.2.2) = h.2.2 then
    TernaryMultinomial.multinomial h.2.2 (m.1 - x.1 - y.1) (m.2.1 - x.2.1 - y.2.1)
        (m.2.2 - x.2.2 - y.2.2) *
      B ^ (stride * (x.1 + y.2.1 + (m.2.2 - x.2.2 - y.2.2)) +
        (x.2.1 + y.2.2 + (m.1 - x.1 - y.1)))
  else 0

/-- `enc B (distJK stride m h)`, summing over the first two rows. -/
def jointPK (stride B : Nat) (m h : ColorCounts) : Nat :=
  dot (numericHistogram h.1) fun x => dot (numericHistogram h.2.1) fun y => jointPickZK stride B m h x y

theorem dot_third_jointK (stride B : Nat) (m h x y : ColorCounts) (N : Nat)
    (hN : (x.1 + y.1 ≤ m.1 ∧ x.2.1 + y.2.1 ≤ m.2.1 ∧ x.2.2 + y.2.2 ≤ m.2.2 ∧
      (m.1 - x.1 - y.1) + (m.2.1 - x.2.1 - y.2.1) + (m.2.2 - x.2.2 - y.2.2) = h.2.2) →
      stride * (x.1 + y.2.1 + (m.2.2 - x.2.2 - y.2.2)) +
        (x.2.1 + y.2.2 + (m.1 - x.1 - y.1)) < N) :
    dot (numericHistogram h.2.2) (fun z => sumTo (fun code =>
      bit (jointEventK stride m code (x, y, z)) * B ^ code) N) = jointPickZK stride B m h x y := by
  rcases m with ⟨m1, m2, m3⟩
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  dsimp only at hN
  unfold numericHistogram
  let z0 : ColorCounts := (m1 - x1 - y1, m2 - x2 - y2, m3 - x3 - y3)
  let ok : Prop := x1 + y1 ≤ m1 ∧ x2 + y2 ≤ m2 ∧ x3 + y3 ≤ m3
  rw [dot_map_congr (simplex h.2.2) _ (g := fun z => if z = z0 then
      (if ok then B ^ (stride * (x1 + y2 + z0.2.2) + (x2 + y3 + z0.1)) else 0) else 0)]
  · rw [dot_pick _ _ z0 _ (simplex_nodup _)]
    unfold jointPickZK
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
    simp only [jointEventK]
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
      have hlt : stride * (x1 + y2 + z0.2.2) + (x2 + y3 + z0.1) < N := by
        simpa only [z0] using hN'
      simp only [he1, he2, he3] at hc ⊢
      simp [hc, hlt, hok]
    · rw [ite_eq_right (fun h => hc h.1)]
      by_cases he : (z1, z2, z3) = z0
      · rw [ite_eq_left he]
        simp only [z0, Prod.mk.injEq] at he
        rw [ite_eq_right (by simp only [ok]; omega)]
      · rw [ite_eq_right he]

theorem jointPK_eq {stride : Nat} (hs : 1 ≤ stride) (B : Nat) (m h : ColorCounts) :
    jointPK stride B m h = enc B (distJK stride m h) := by
  unfold distJK
  rw [enc_range]
  unfold numericTableProducts
  simp only [← dot_mul_right]
  rw [← dot_sumTo]
  unfold jointPK
  apply dot_map_congr
  intro x hx
  rw [← dot_sumTo]
  apply dot_map_congr
  intro y hy
  rw [← dot_sumTo]
  rcases m with ⟨m1, m2, m3⟩
  rcases h with ⟨h1, h2, h3⟩
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  have hx' : x1 + x2 + x3 = h1 := (mem_simplex _ _ _ _).mp hx
  have hy' : y1 + y2 + y3 = h2 := (mem_simplex _ _ _ _).mp hy
  exact (dot_third_jointK stride B (m1, m2, m3) (h1, h2, h3) (x1, x2, x3) (y1, y2, y3) _ (by
    intro hok
    rcases hok with ⟨hc1, hc2, hc3, hsz⟩
    dsimp only at hc1 hc2 hc3 hsz ⊢
    have hsum : m1 + m2 + m3 = h1 + h2 + h3 := by omega
    have ha : (x1 + y2 + (m3 - x3 - y3)) + (x2 + y3 + (m1 - x1 - y1)) ≤ h1 + h2 + h3 := by
      omega
    have hmul : (stride - 1) * (x1 + y2 + (m3 - x3 - y3)) ≤
        (stride - 1) * (h1 + h2 + h3) := Nat.mul_le_mul_left _ (by omega)
    have e1 : stride * (x1 + y2 + (m3 - x3 - y3)) =
        (stride - 1) * (x1 + y2 + (m3 - x3 - y3)) + (x1 + y2 + (m3 - x3 - y3)) := by
      cases stride with | zero => omega | succ d => simp [Nat.succ_mul]
    have e2 : stride * (h1 + h2 + h3) =
        (stride - 1) * (h1 + h2 + h3) + (h1 + h2 + h3) := by
      cases stride with | zero => omega | succ d => simp [Nat.succ_mul]
    omega)).symm

/-- **Fast single-pass packed 2D joint accumulator** using clipped `sumSimplexClip` and `<<<`. -/
def jointDistFast (stride w : Nat) (m h : ColorCounts) : Nat :=
  if m.1 + m.2.1 + m.2.2 = h.1 + h.2.1 + h.2.2 then
    sumSimplexClip h.1 m.1 m.2.1 m.2.2 fun x0 x1 x2 =>
      let r0 := m.1 - x0; let r1 := m.2.1 - x1; let r2 := m.2.2 - x2
      sumSimplexClip h.2.1 r0 r1 r2 fun y0 y1 y2 =>
        let z0 := r0 - y0; let z1 := r1 - y1; let z2 := r2 - y2
        let code := stride * (x0 + y1 + z2) + (x1 + y2 + z0)
        multFast h.2.2 z0 z1 z2 <<< (w * code)
  else 0

theorem shiftLeft_mul_eq_pow (v w code : Nat) : v <<< (w * code) = v * (2 ^ w) ^ code := by
  rw [Nat.shiftLeft_eq, Nat.pow_mul]

theorem dot_zero_of {α : Type} (l : ExactPairConvolution.Histogram α) (f : α → Nat)
    (h : ∀ p ∈ l, f p.1 = 0) : dot l f = 0 := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, n⟩
    simp only [dot, h (a, n) List.mem_cons_self, Nat.mul_zero, Nat.zero_add]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem jointDistFast_eq_enc {stride : Nat} (hs : 1 ≤ stride) (w : Nat) (m h : ColorCounts) :
    jointDistFast stride w m h = enc (2 ^ w) (distJK stride m h) := by
  rw [← jointPK_eq hs (2 ^ w) m h]
  rcases m with ⟨m1, m2, m3⟩
  rcases h with ⟨h1, h2, h3⟩
  unfold jointDistFast jointPK
  dsimp only
  by_cases htot : m1 + m2 + m3 = h1 + h2 + h3
  · simp only [htot, ite_true]
    rw [dot_numericHistogram_eq_clip h1 m1 m2 m3 _ (fun x0 x1 x2 _ hbad => by
      exact dot_zero_of _ _ fun y _ => by
        unfold jointPickZK
        dsimp only
        rw [ite_eq_right (by omega)])]
    unfold sumSimplexClip
    apply sumTo_congr
    intro x0 hx0
    apply sumTo_congr
    intro x1 hx1
    by_cases hx2 : h1 - x0 - x1 ≤ m3
    · simp only [hx2, ite_true]
      congr 1
      rw [dot_numericHistogram_eq_clip h2 (m1 - x0) (m2 - x1) (m3 - (h1 - x0 - x1)) _
        (fun y0 y1 y2 _ hbad => by
          unfold jointPickZK
          dsimp only
          rw [ite_eq_right (by omega)])]
      unfold sumSimplexClip
      apply sumTo_congr
      intro y0 hy0
      apply sumTo_congr
      intro y1 hy1
      by_cases hy2 : h2 - y0 - y1 ≤ m3 - (h1 - x0 - x1)
      · simp only [hy2, ite_true]
        congr 1
        unfold jointPickZK
        dsimp only
        have hok : x0 + y0 ≤ m1 ∧ x1 + y1 ≤ m2 ∧ (h1 - x0 - x1) + (h2 - y0 - y1) ≤ m3 ∧
            (m1 - x0 - y0) + (m2 - x1 - y1) + (m3 - (h1 - x0 - x1) - (h2 - y0 - y1)) = h3 := by
          omega
        simp only [hok, and_self, ite_true, shiftLeft_mul_eq_pow, multFast_eq hok.2.2.2]
      · simp [hy2]
    · simp [hx2]
  · simp only [htot, ite_false]
    symm
    refine dot_zero_of _ _ fun px hpx => ?_
    rcases List.mem_map.mp hpx with ⟨⟨x1, x2, x3⟩, hx, rfl⟩
    refine dot_zero_of _ _ fun py hpy => ?_
    rcases List.mem_map.mp hpy with ⟨⟨y1, y2, y3⟩, hy, rfl⟩
    have hx' : x1 + x2 + x3 = h1 := (mem_simplex _ _ _ _).mp hx
    have hy' : y1 + y2 + y3 = h2 := (mem_simplex _ _ _ _).mp hy
    unfold jointPickZK
    dsimp only
    rw [ite_eq_right (by omega)]

/-- **Fast single-pass packed 1D accumulator** using clipped `sumSimplexClip` and `<<<`. -/
def dist1DFast (w : Nat) (m h : ColorCounts) : Nat :=
  if m.1 + m.2.1 + m.2.2 = h.1 + h.2.1 + h.2.2 then
    sumSimplexClip h.1 m.1 m.2.1 m.2.2 fun x0 x1 x2 =>
      let r0 := m.1 - x0; let r1 := m.2.1 - x1; let r2 := m.2.2 - x2
      sumSimplexClip h.2.1 r0 r1 r2 fun y0 y1 y2 =>
        let z0 := r0 - y0; let z1 := r1 - y1; let z2 := r2 - y2
        multFast h.2.2 z0 z1 z2 <<< (w * (x0 + y1 + z2))
  else 0

theorem dist1DFast_eq_enc (w : Nat) (m h : ColorCounts) :
    dist1DFast w m h = enc (2 ^ w) (distL m h) := by
  rw [← distP_eq (2 ^ w) m h]
  rcases m with ⟨m1, m2, m3⟩
  rcases h with ⟨h1, h2, h3⟩
  unfold dist1DFast distP
  dsimp only
  by_cases htot : m1 + m2 + m3 = h1 + h2 + h3
  · simp only [htot, ite_true]
    rw [dot_numericHistogram_eq_clip h1 m1 m2 m3 _ (fun x0 x1 x2 _ hbad => by
      exact dot_zero_of _ _ fun y _ => by
        unfold pickZ
        dsimp only
        rw [ite_eq_right (by omega)])]
    unfold sumSimplexClip
    apply sumTo_congr
    intro x0 hx0
    apply sumTo_congr
    intro x1 hx1
    by_cases hx2 : h1 - x0 - x1 ≤ m3
    · simp only [hx2, ite_true]
      congr 1
      rw [dot_numericHistogram_eq_clip h2 (m1 - x0) (m2 - x1) (m3 - (h1 - x0 - x1)) _
        (fun y0 y1 y2 _ hbad => by
          unfold pickZ
          dsimp only
          rw [ite_eq_right (by omega)])]
      unfold sumSimplexClip
      apply sumTo_congr
      intro y0 hy0
      apply sumTo_congr
      intro y1 hy1
      by_cases hy2 : h2 - y0 - y1 ≤ m3 - (h1 - x0 - x1)
      · simp only [hy2, ite_true]
        congr 1
        unfold pickZ
        dsimp only
        have hok : x0 + y0 ≤ m1 ∧ x1 + y1 ≤ m2 ∧ (h1 - x0 - x1) + (h2 - y0 - y1) ≤ m3 ∧
            (m1 - x0 - y0) + (m2 - x1 - y1) + (m3 - (h1 - x0 - x1) - (h2 - y0 - y1)) = h3 := by
          omega
        simp only [hok, and_self, ite_true, shiftLeft_mul_eq_pow, multFast_eq hok.2.2.2]
      · simp [hy2]
    · simp [hx2]
  · simp only [htot, ite_false]
    symm
    refine dot_zero_of _ _ fun px hpx => ?_
    rcases List.mem_map.mp hpx with ⟨⟨x1, x2, x3⟩, hx, rfl⟩
    refine dot_zero_of _ _ fun py hpy => ?_
    rcases List.mem_map.mp hpy with ⟨⟨y1, y2, y3⟩, hy, rfl⟩
    have hx' : x1 + x2 + x3 = h1 := (mem_simplex _ _ _ _).mp hx
    have hy' : y1 + y2 + y3 = h2 := (mem_simplex _ _ _ _).mp hy
    unfold pickZ
    dsimp only
    rw [ite_eq_right (by omega)]

/-! ## `C₃` invariance of `distJK` and `distL`, and `S₃` symmetry -/

theorem count_map_digit_words (g : Digit → Digit)
    (hsum : ∀ F : Digit → Nat, F (g .a) + F (g .b) + F (g .c) = F .a + F .b + F .c) :
    ∀ (n : Nat) (P : Word → Bool), count (fun u => P (u.map g)) (words n) = count P (words n)
  | 0, _ => rfl
  | n + 1, P => by
    simp only [words, count_append, count_map]
    have h1 := count_map_digit_words g hsum n (fun u => P (g .a :: u))
    have h2 := count_map_digit_words g hsum n (fun u => P (g .b :: u))
    have h3 := count_map_digit_words g hsum n (fun u => P (g .c :: u))
    have e1 : (fun x => P ((Digit.a :: x).map g)) = fun x => P (g .a :: x.map g) := rfl
    have e2 : (fun x => P ((Digit.b :: x).map g)) = fun x => P (g .b :: x.map g) := rfl
    have e3 : (fun x => P ((Digit.c :: x).map g)) = fun x => P (g .c :: x.map g) := rfl
    show count (fun x => P ((Digit.a :: x).map g)) (words n) +
        count (fun x => P ((Digit.b :: x).map g)) (words n) +
        count (fun x => P ((Digit.c :: x).map g)) (words n) =
      count (fun x => P (Digit.a :: x)) (words n) +
        count (fun x => P (Digit.b :: x)) (words n) +
        count (fun x => P (Digit.c :: x)) (words n)
    rw [e1, e2, e3, h1, h2, h3]
    exact hsum (fun d => count (fun x => P (d :: x)) (words n))

theorem count_bijection_words {n : Nat} (P Q : Word → Bool)
    (hPQ : ∀ u, u.length = n → P (negWord u) = Q u) :
    count P (words n) = count Q (words n) := by
  have h1 := count_map_digit_words negDigit (fun F => by simp [negDigit]; omega) n P
  rw [← h1]
  apply count_congr_mem
  intro u hu
  exact hPQ u ((mem_words_iff_length u n).mp hu)

theorem count_shiftWord_words (d : Digit) (n : Nat) (P : Word → Bool) :
    count (fun u => P (shiftWord d u)) (words n) = count P (words n) :=
  count_map_digit_words (fun x => addDigit x d)
    (fun F => by cases d <;> simp [addDigit] <;> omega) n P

theorem differenceWord_shift_both (d : Digit) :
    ∀ c u : Word, differenceWord (shiftWord d c) (shiftWord d u) = differenceWord c u
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    show diff (addDigit x d) (addDigit y d) :: differenceWord (shiftWord d xs) (shiftWord d ys) =
      diff x y :: differenceWord xs ys
    rw [differenceWord_shift_both d xs ys]
    congr 1
    cases d <;> cases x <;> cases y <;> rfl

theorem shiftCounts_inv (d : Digit) (h : ColorCounts) :
    shiftCounts (negDigit d) (shiftCounts d h) = h := by
  rcases h with ⟨a, b, c⟩
  cases d <;> rfl

theorem shiftCounts_comm (d₁ d₂ : Digit) (h : ColorCounts) :
    shiftCounts d₁ (shiftCounts d₂ h) = shiftCounts d₂ (shiftCounts d₁ h) := by
  rcases h with ⟨a, b, c⟩
  cases d₁ <;> cases d₂ <;> rfl

/-- **`C₃` simultaneous shift invariance of `distJK`.** -/
theorem distJK_shift (stride : Nat) (d : Digit) (m h : ColorCounts) :
    distJK stride (shiftCounts d m) (shiftCounts d h) = distJK stride m h := by
  have h1 := distJK_wordCounts stride (shiftCounts d m) (shiftWord d (wordOf h))
  rw [wordCounts_shiftWord, wordCounts_wordOf, shiftWord_length, length_wordOf] at h1
  have h2 := distJK_wordCounts stride m (wordOf h)
  rw [wordCounts_wordOf, length_wordOf] at h2
  rw [h1, h2]
  congr 1
  funext code
  rw [← count_shiftWord_words d (h.1 + h.2.1 + h.2.2)]
  apply count_congr_mem
  intro u _
  rw [wordCounts_shiftWord]
  unfold diffCodeK
  rw [differenceWord_shift_both]
  have heq : (shiftCounts d (wordCounts u) = shiftCounts d m) ↔ (wordCounts u = m) :=
    ⟨fun he => by have := congrArg (shiftCounts (negDigit d)) he; rwa [shiftCounts_inv, shiftCounts_inv] at this,
     fun he => congrArg _ he⟩
  by_cases hwm : wordCounts u = m
  · simp [hwm]
  · have hne : shiftCounts d (wordCounts u) ≠ shiftCounts d m := fun e => hwm (heq.mp e)
    simp [hwm, hne]

/-- **`C₃` simultaneous shift invariance of 1D `distL`.** -/
theorem distL_shift (d : Digit) (m h : ColorCounts) :
    distL (shiftCounts d m) (shiftCounts d h) = distL m h := by
  have h1 := distL_wordCounts (shiftCounts d m) (shiftWord d (wordOf h))
  rw [wordCounts_shiftWord, wordCounts_wordOf, shiftWord_length, length_wordOf] at h1
  have h2 := distL_wordCounts m (wordOf h)
  rw [wordCounts_wordOf, length_wordOf] at h2
  rw [h1, h2]
  congr 1
  funext k
  rw [← count_shiftWord_words d (h.1 + h.2.1 + h.2.2)]
  apply count_congr_mem
  intro u _
  rw [wordCounts_shiftWord]
  have hagree : agreeW (shiftWord d (wordOf h)) (shiftWord d u) = agreeW (wordOf h) u := by
    have ha : ∀ a b : Word, agreeW (shiftWord d a) (shiftWord d b) = agreeW a b := by
      intro a
      induction a with
      | nil => intro b; cases b <;> rfl
      | cons x xs ih =>
        intro b
        cases b with
        | nil => rfl
        | cons y ys =>
          show bit (decide (addDigit x d = addDigit y d)) + agreeW (shiftWord d xs) (shiftWord d ys) =
            bit (decide (x = y)) + agreeW xs ys
          rw [ih ys]
          congr 1
          cases d <;> cases x <;> cases y <;> rfl
    exact ha _ _
  rw [hagree]
  have heq : (shiftCounts d (wordCounts u) = shiftCounts d m) ↔ (wordCounts u = m) :=
    ⟨fun he => by have := congrArg (shiftCounts (negDigit d)) he; rwa [shiftCounts_inv, shiftCounts_inv] at this,
     fun he => congrArg _ he⟩
  by_cases hwm : wordCounts u = m
  · simp [hwm]
  · have hne : shiftCounts d (wordCounts u) ≠ shiftCounts d m := fun e => hwm (heq.mp e)
    simp [hwm, hne]

/-- The canonical balanced orientation of size `s`: `(q + (r > 0), q + (r > 1), q)`. -/
def balanced0 (s : Nat) : ColorCounts :=
  (s / 3 + if 0 < s % 3 then 1 else 0, s / 3 + if 1 < s % 3 then 1 else 0, s / 3)

theorem balanced0_mem (s : Nat) : balanced0 s ∈ balancedOf s := by
  have hr : s % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold balanced0 balancedOf
  rcases (show s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 by omega) with h | h | h <;> simp [h]

theorem balanced0_total (s : Nat) : (balanced0 s).1 + (balanced0 s).2.1 + (balanced0 s).2.2 = s :=
  total_of_mem_balancedOf (balanced0_mem s)

theorem multinomial_of_mem_balancedOf {s : Nat} {m : ColorCounts} (hm : m ∈ balancedOf s) :
    TernaryMultinomial.multinomial s m.1 m.2.1 m.2.2 = tauOf s := by
  have hr : s % 3 < 3 := Nat.mod_lt _ (by decide)
  have hdiv : 3 * (s / 3) + s % 3 = s := Nat.div_add_mod s 3
  have h1 : (s + 1) / 3 = s / 3 + if s % 3 = 2 then 1 else 0 := by
    have hd1 := Nat.div_add_mod (s + 1) 3
    have hm1 : (s + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 by omega) with h | h | h <;> simp [h] <;> omega
  have h2 : (s + 2) / 3 = s / 3 + if s % 3 = 0 then 0 else 1 := by
    have hd2 := Nat.div_add_mod (s + 2) 3
    have hm2 : (s + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 by omega) with h | h | h <;> simp [h] <;> omega
  unfold tauOf TernaryMultinomial.multinomial TernaryMultinomial.denominator
  rw [h1, h2]
  unfold balancedOf at hm
  rcases (show s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 by omega) with h | h | h
  · simp only [h, ite_true, List.mem_singleton] at hm
    rw [hm]; simp [h]
  · simp only [h, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> simp [h] <;> congr 1 <;> ac_rfl
  · simp only [h, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      ite_false, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> simp [h] <;> congr 1 <;> ac_rfl

theorem balanced0_multinomial (s : Nat) :
    TernaryMultinomial.multinomial s (balanced0 s).1 (balanced0 s).2.1 (balanced0 s).2.2 = tauOf s :=
  multinomial_of_mem_balancedOf (balanced0_mem s)

/-- Every balanced orientation of size `s` is a `C₃` cyclic shift of `balanced0 s`. -/
theorem exists_shift_of_mem_balancedOf {s : Nat} {m : ColorCounts} (hm : m ∈ balancedOf s) :
    ∃ d : Digit, m = shiftCounts d (balanced0 s) := by
  have hr : s % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold balancedOf at hm
  unfold balanced0
  rcases (show s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 by omega) with h | h | h
  · simp only [h, ite_true, List.mem_singleton] at hm
    exact ⟨.a, by simp [hm, shiftCounts, h]⟩
  · simp only [h, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨.a, by simp [shiftCounts, h]⟩
    · exact ⟨.b, by simp [shiftCounts, h]⟩
    · exact ⟨.c, by simp [shiftCounts, h]⟩
  · simp only [h, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      ite_false, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨.a, by simp [shiftCounts, h]⟩
    · exact ⟨.c, by simp [shiftCounts, h]⟩
    · exact ⟨.b, by simp [shiftCounts, h]⟩

/-- Swap the `b` and `c` colour counts (matching `negWord`). -/
def negCounts : ColorCounts → ColorCounts
  | (a, b, c) => (a, c, b)

theorem negCounts_negCounts (h : ColorCounts) : negCounts (negCounts h) = h := by
  rcases h with ⟨a, b, c⟩; rfl

theorem negCounts_shiftCounts (d : Digit) (h : ColorCounts) :
    negCounts (shiftCounts d h) = shiftCounts (negDigit d) (negCounts h) := by
  rcases h with ⟨a, b, c⟩
  cases d <;> rfl

theorem negCounts_mem_balancedOf {s : Nat} {m : ColorCounts} (hm : m ∈ balancedOf s) :
    negCounts m ∈ balancedOf s := by
  have hr : s % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold balancedOf at hm ⊢
  rcases (show s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 by omega) with h | h | h
  · simp only [h, ite_true, List.mem_singleton] at hm ⊢; rw [hm]; rfl
  · simp only [h, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true,
      List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl <;> simp [negCounts]
  · simp only [h, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      ite_false, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl <;> simp [negCounts]

theorem badWord_negWord (k i : Nat) (e w : Word) :
    badWord k i (negWord e) (negWord w) = badWord k i e w := by
  unfold badWord
  rw [differenceWord_neg, wordCounts_neg]
  rcases wordCounts (differenceWord e w) with ⟨x, y, z⟩
  show (!good k i (x, z, y)) = (!good k i (x, y, z))
  rw [good_swap]

theorem selectT_negWord : ∀ (mask : List Bool) (w : Word),
    selectT mask (negWord w) = negWord (selectT mask w)
  | [], _ => rfl
  | true :: _, [] => rfl
  | false :: _, [] => rfl
  | true :: ms, d :: ds => by
    show negDigit d :: selectT ms (negWord ds) = negDigit d :: negWord (selectT ms ds)
    rw [selectT_negWord ms ds]
  | false :: ms, _ :: ds => selectT_negWord ms ds

theorem inS_negWord (bs : List (Fin 9)) (m : Fin 9 → ColorCounts) (w : Word) :
    inS bs (fun b => negCounts (m b)) (negWord w) = inS bs m w := by
  unfold inS
  apply all_congr_mem
  intro b _
  rw [selectT_negWord, wordCounts_neg]
  have heq : ∀ c : ColorCounts, (negCounts c = negCounts (m b)) ↔ (c = m b) := fun c =>
    ⟨fun h => by have := congrArg negCounts h; rwa [negCounts_negCounts, negCounts_negCounts] at this,
     fun h => congrArg negCounts h⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact heq _

theorem esub_negWord {κ : Type} [DecidableEq κ] (b : κ) :
    ∀ (cs : List (κ × Digit)),
      esub b (cs.map fun q => (q.1, negDigit q.2)) = negWord (esub b cs)
  | [] => rfl
  | (k, x) :: cs => by
    simp only [List.map_cons, esub]
    split
    · simp only [negWord, List.map_cons, esub_negWord b cs]
    · exact esub_negWord b cs

theorem count_bad_negWord (k i n : Nat) (bs : List (Fin 9)) (m : Fin 9 → ColorCounts) (e : Word) :
    count (fun w => inS bs m w && badWord k i e w) (words n) =
      count (fun w => inS bs (fun b => negCounts (m b)) w && badWord k i (negWord e) w) (words n) := by
  symm
  refine count_bijection_words _ _ fun u _ => ?_
  rw [inS_negWord, badWord_negWord]

/-! ## Single-pass bank membership & validity checks (zero overflow ceiling) -/

/-- A 2D joint bank in `(stride, w)` contains every `enc (2^w) (distJK stride m h)`. -/
def JointBankForK (stride w : Nat) (bankOf : Nat → List Nat) (s : Nat) : Prop :=
  ∀ m ∈ balancedOf s, ∀ h ∈ simplex s, enc (2 ^ w) (distJK stride m h) ∈ bankOf s

/-- An `S₃` orbit bank in `(stride, w)` contains at least one `S₃` image `(sgn, δ)` of every
`(m, h)` pair. -/
def JointBankS3ForK (stride w : Nat) (bankS3 : Nat → List Nat) (s : Nat) : Prop :=
  ∀ m ∈ balancedOf s, ∀ h ∈ simplex s,
    ∃ (sgn : Bool) (δ : Digit),
      enc (2 ^ w) (distJK stride (if sgn then negCounts m else m)
        (shiftCounts δ (if sgn then negCounts h else h))) ∈ bankS3 s

/-- Complete `k`-parametric 2D bank facts for size `s`. -/
structure JointBankFactsK (stride w : Nat) (bankS3 bankOf : Nat → List Nat) (s : Nat) : Prop where
  mem : JointBankForK stride w bankOf s
  s3 : JointBankS3ForK stride w bankS3 s
  valid : JointBankValid (2 ^ w) (stride * s) (tauOf s) (bankOf s)
  validS3 : JointBankValid (2 ^ w) (stride * s) (tauOf s) (bankS3 s)

theorem shiftCounts_add (d1 d2 : Digit) (h : ColorCounts) :
    shiftCounts d1 (shiftCounts d2 h) = shiftCounts (addDigit d1 d2) h := by
  rcases h with ⟨x, y, z⟩; cases d1 <;> cases d2 <;> rfl

theorem shiftCounts_inv' (d : Digit) (h : ColorCounts) :
    shiftCounts d (shiftCounts (negDigit d) h) = h := by
  rcases h with ⟨x, y, z⟩; cases d <;> rfl

theorem negCounts_balanced0 (s : Nat) :
    negCounts (balanced0 s) = shiftCounts (if s % 3 = 2 then .c else .a) (balanced0 s) := by
  have hr : s % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold balanced0 negCounts shiftCounts
  rcases (show s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 by omega) with h | h | h <;> simp [h]

theorem shiftCounts_balanced0_mod3 {s : Nat} (h0 : s % 3 = 0) (d : Digit) :
    shiftCounts d (balanced0 s) = balanced0 s := by
  unfold balanced0 shiftCounts
  cases d <;> simp [h0]

theorem agreeW_negWord : ∀ c u : Word, agreeW (negWord c) (negWord u) = agreeW c u
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    show bit (negDigit x == negDigit y) + agreeW (negWord xs) (negWord ys) =
      bit (x == y) + agreeW xs ys
    rw [agreeW_negWord xs ys]
    congr 1; cases x <;> cases y <;> rfl

theorem distL_neg (m h : ColorCounts) : distL (negCounts m) (negCounts h) = distL m h := by
  have h1 := distL_wordCounts (negCounts m) (negWord (wordOf h))
  have h2 := distL_wordCounts m (wordOf h)
  rw [wordCounts_neg, wordCounts_wordOf, negWord_length, length_wordOf] at h1
  have hnh : (h.1, h.2.2, h.2.1) = negCounts h := by rcases h with ⟨a, b, c⟩; rfl
  rw [hnh] at h1
  rw [wordCounts_wordOf, length_wordOf] at h2
  rw [h1, h2]
  congr 1
  funext k
  rw [← count_map_digit_words negDigit (fun F => by simp [negDigit]; omega)]
  apply count_congr_mem
  intro u _
  have hn : u.map negDigit = negWord u := rfl
  have hwu : ((wordCounts u).1, (wordCounts u).2.2, (wordCounts u).2.1) = negCounts (wordCounts u) := by
    rcases wordCounts u with ⟨a, b, c⟩; rfl
  rw [hn, wordCounts_neg, hwu, agreeW_negWord]
  have hwc : (negCounts (wordCounts u) = negCounts m) ↔ (wordCounts u = m) :=
    ⟨fun e => by rw [← negCounts_negCounts (wordCounts u), ← negCounts_negCounts m, e],
     fun e => e ▸ rfl⟩
  simp only [decide_eq_decide.mpr hwc]

/-- Fundamental `S₃` domain of `simplex s`: all `(a, b, c)` with `a + b + c = s` and `c ≤ b ≤ a`. -/
def fundDomain (s : Nat) : List ColorCounts :=
  (List.range (s + 1)).flatMap fun a =>
    (List.range (min a (s - a) + 1)).filterMap fun b =>
      let c := s - a - b
      if c ≤ b then some (a, b, c) else none

theorem mem_fundDomain_iff (s a b c : Nat) :
    (a, b, c) ∈ fundDomain s ↔ a + b + c = s ∧ b ≤ a ∧ c ≤ b := by
  unfold fundDomain
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a', ha', b', hb', hc⟩
    by_cases hcb : s - a' - b' ≤ b'
    · simp only [hcb, ite_true, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl, rfl⟩
      omega
    · simp [hcb] at hc
  · rintro ⟨htot, hba, hcb⟩
    refine ⟨a, by omega, b, by omega, ?_⟩
    simp [show s - a - b = c by omega, hcb]

/-- Deduplicated `S₃` orbit of `(a, b, c)` in `simplex s`. -/
def orb6 (a b c : Nat) : List ColorCounts :=
  [(a, b, c), (c, a, b), (b, c, a), (a, c, b), (b, a, c), (c, b, a)].eraseDups

/-- Single-pass 1×-evaluation kernel check verifying `JointBankForK`, `JointBankS3ForK`, AND
`JointBankValid` for BOTH `bank` and `bankS3` of size `s`!
* For `s % 3 = 0`, exploits `C₃` invariance of `balanced0 s = (q, q, q)` to evaluate only 2 triples per
  `fundDomain` point (`21×` faster than naive 7× evaluation!).
* For `s % 3 ≠ 0`, evaluates each `simplex s` point strictly once across `orb6` (`7×` faster!). -/
def jointBankAllOK (stride w s : Nat) (bank bankS3 : List Nat) : Bool :=
  let m := balanced0 s
  let fd := fundDomain s
  if s % 3 = 0 then
    let pairs := fd.map fun h =>
      let d1 := jointDistFast stride w m h
      let d2 := jointDistFast stride w m (negCounts h)
      (d1, d2)
    let allD := pairs.flatMap fun p => [p.1, p.2]
    pairs.all (fun p => bank.contains p.1 && bank.contains p.2 &&
      (bankS3.contains p.1 || bankS3.contains p.2)) &&
    bank.all (fun x => allD.contains x) &&
    bankS3.all (fun x => bank.contains x)
  else
    let groups := fd.map fun (a, b, c) => (orb6 a b c).map (jointDistFast stride w m)
    let allD := groups.flatMap id
    groups.all (fun ds => ds.all (fun x => bank.contains x) && ds.any (fun x => bankS3.contains x)) &&
    bank.all (fun x => allD.contains x) &&
    bankS3.all (fun x => bank.contains x)

theorem mem_orb6_of_perm (a b c : Nat) :
    ∀ h : ColorCounts,
      h ∈ [(a, b, c), (c, a, b), (b, c, a), (a, c, b), (b, a, c), (c, b, a)] →
      h ∈ orb6 a b c := by
  intro h hh
  unfold orb6
  exact List.mem_eraseDups.mpr hh

theorem exists_fundDomain_of_simplex {s : Nat} {h : ColorCounts} (hh : h ∈ simplex s) :
    ∃ h0 ∈ fundDomain s,
      (∃ δ : Digit, h = shiftCounts δ h0) ∨ (∃ δ : Digit, h = shiftCounts δ (negCounts h0)) := by
  rcases h with ⟨x, y, z⟩
  have htot : x + y + z = s := (mem_simplex s x y z).mp hh
  by_cases hxy : y ≤ x
  · by_cases hyz : z ≤ y
    · exact ⟨(x, y, z), (mem_fundDomain_iff s x y z).mpr ⟨by omega, hxy, hyz⟩, Or.inl ⟨.a, rfl⟩⟩
    · by_cases hxz : z ≤ x
      · exact ⟨(x, z, y), (mem_fundDomain_iff s x z y).mpr ⟨by omega, hxz, by omega⟩, Or.inr ⟨.a, rfl⟩⟩
      · exact ⟨(z, x, y), (mem_fundDomain_iff s z x y).mpr ⟨by omega, by omega, hxy⟩, Or.inl ⟨.c, rfl⟩⟩
  · by_cases hxz : z ≤ x
    · exact ⟨(y, x, z), (mem_fundDomain_iff s y x z).mpr ⟨by omega, by omega, hxz⟩, Or.inr ⟨.b, rfl⟩⟩
    · by_cases hyz : z ≤ y
      · exact ⟨(y, z, x), (mem_fundDomain_iff s y z x).mpr ⟨by omega, hyz, by omega⟩, Or.inl ⟨.b, rfl⟩⟩
      · exact ⟨(z, y, x), (mem_fundDomain_iff s z y x).mpr ⟨by omega, by omega, by omega⟩, Or.inr ⟨.c, rfl⟩⟩

theorem jointBankFactsK_of_allOK {stride w s : Nat} (hs : 1 ≤ stride)
    {bankS3 bankOf : Nat → List Nat}
    (hok : jointBankAllOK stride w s (bankOf s) (bankS3 s) = true) :
    JointBankFactsK stride w bankS3 bankOf s := by
  have hpos_lift : ∀ (d δ : Digit) (h0 : ColorCounts),
      jointDistFast stride w (balanced0 s) (shiftCounts δ h0) ∈ bankS3 s →
      ∃ (sgn : Bool) (δ' : Digit),
        enc (2 ^ w) (distJK stride
          (if sgn then negCounts (shiftCounts d (balanced0 s)) else shiftCounts d (balanced0 s))
          (shiftCounts δ' (if sgn then negCounts (shiftCounts d h0) else shiftCounts d h0))) ∈ bankS3 s := by
    intro d δ h0 hmem'
    refine ⟨false, δ, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    rw [shiftCounts_comm δ d, distJK_shift, ← jointDistFast_eq_enc hs w]
    exact hmem'
  have hneg_lift : ∀ (d δ : Digit) (h0 : ColorCounts),
      jointDistFast stride w (balanced0 s) (shiftCounts δ (negCounts h0)) ∈ bankS3 s →
      ∃ (sgn : Bool) (δ' : Digit),
        enc (2 ^ w) (distJK stride
          (if sgn then negCounts (shiftCounts d (balanced0 s)) else shiftCounts d (balanced0 s))
          (shiftCounts δ' (if sgn then negCounts (shiftCounts d h0) else shiftCounts d h0))) ∈ bankS3 s := by
    intro d δ h0 hmem'
    let δ₀ : Digit := if s % 3 = 2 then .c else .a
    refine ⟨true, addDigit δ₀ δ, ?_⟩
    simp only [ite_true]
    rw [negCounts_shiftCounts, negCounts_shiftCounts, negCounts_balanced0]
    change enc (2 ^ w) (distJK stride
      (shiftCounts (negDigit d) (shiftCounts δ₀ (balanced0 s)))
      (shiftCounts (addDigit δ₀ δ) (shiftCounts (negDigit d) (negCounts h0)))) ∈ bankS3 s
    rw [shiftCounts_add, shiftCounts_add]
    have h1 : addDigit (addDigit δ₀ δ) (negDigit d) = addDigit (addDigit (negDigit d) δ₀) δ := by
      cases δ <;> cases δ₀ <;> cases d <;> rfl
    have h2 : shiftCounts (addDigit (addDigit (negDigit d) δ₀) δ) (negCounts h0) =
        shiftCounts (addDigit (negDigit d) δ₀) (shiftCounts δ (negCounts h0)) :=
      (shiftCounts_add _ _ _).symm
    rw [h1, h2, distJK_shift, ← jointDistFast_eq_enc hs w]
    exact hmem'
  unfold jointBankAllOK at hok
  by_cases hm3 : s % 3 = 0
  · simp only [hm3, ite_true, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      List.mem_flatMap, List.mem_map, List.elem_iff] at hok
    obtain ⟨⟨hfd_ok, hbank_sub⟩, hs3_sub⟩ := hok
    have hmem : JointBankForK stride w bankOf s := by
      intro m hm h hh
      obtain ⟨d, rfl⟩ := exists_shift_of_mem_balancedOf hm
      let h0 := shiftCounts (negDigit d) h
      have hh0 : h0 ∈ simplex s := mem_simplex_shiftCounts (negDigit d) hh
      have hshift : shiftCounts d h0 = h := by
        simp only [h0]; have hnn : negDigit (negDigit d) = d := by cases d <;> rfl
        have := shiftCounts_inv (negDigit d) h; rwa [hnn] at this
      rw [← hshift, distJK_shift]
      obtain ⟨hf, hfm, ⟨δ, hfeq⟩ | ⟨δ, hfeq⟩⟩ := exists_fundDomain_of_simplex hh0
      · rw [hfeq, ← shiftCounts_balanced0_mod3 hm3 δ, distJK_shift, ← jointDistFast_eq_enc hs w]
        exact (hfd_ok _ ⟨hf, hfm, rfl⟩).1.1
      · rw [hfeq, ← shiftCounts_balanced0_mod3 hm3 δ, distJK_shift, ← jointDistFast_eq_enc hs w]
        exact (hfd_ok _ ⟨hf, hfm, rfl⟩).1.2
    have hvalid : JointBankValid (2 ^ w) (stride * s) (tauOf s) (bankOf s) := by
      intro x hx
      obtain ⟨p, ⟨hf, hfm, rfl⟩, hxp⟩ := hbank_sub x hx
      rcases hf with ⟨a, b, c⟩
      have htot := ((mem_fundDomain_iff s a b c).mp hfm).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
      rcases hxp with rfl | rfl
      · refine ⟨distJK stride (balanced0 s) (a, b, c), jointDistFast_eq_enc hs w _ _, ?_, ?_⟩
        · rw [distJK_sum hs, htot, balanced0_multinomial]
        · rw [distJK_length, htot]
      · refine ⟨distJK stride (balanced0 s) (negCounts (a, b, c)), jointDistFast_eq_enc hs w _ _, ?_, ?_⟩
        · rw [distJK_sum hs, show (negCounts (a, b, c)).1 + (negCounts (a, b, c)).2.1 +
            (negCounts (a, b, c)).2.2 = s by simp [negCounts]; omega, balanced0_multinomial]
        · rw [distJK_length, show (negCounts (a, b, c)).1 + (negCounts (a, b, c)).2.1 +
            (negCounts (a, b, c)).2.2 = s by simp [negCounts]; omega]
    have hvalidS3 : JointBankValid (2 ^ w) (stride * s) (tauOf s) (bankS3 s) :=
      fun x hx => hvalid x (hs3_sub x hx)
    have hs3 : JointBankS3ForK stride w bankS3 s := by
      intro m hm h hh
      obtain ⟨d, rfl⟩ := exists_shift_of_mem_balancedOf hm
      let h0 := shiftCounts (negDigit d) h
      have hh0 : h0 ∈ simplex s := mem_simplex_shiftCounts (negDigit d) hh
      have hshift : shiftCounts d h0 = h := by
        simp only [h0]; have hnn : negDigit (negDigit d) = d := by cases d <;> rfl
        have := shiftCounts_inv (negDigit d) h; rwa [hnn] at this
      rw [← hshift]
      obtain ⟨hf, hfm, ⟨δ, hfeq⟩ | ⟨δ, hfeq⟩⟩ := exists_fundDomain_of_simplex hh0
      · rcases (hfd_ok _ ⟨hf, hfm, rfl⟩).2 with h1 | h2
        · have h1' : jointDistFast stride w (balanced0 s) (shiftCounts (negDigit δ) h0) ∈ bankS3 s := by
            rw [hfeq, shiftCounts_inv]; exact h1
          exact hpos_lift d (negDigit δ) h0 h1'
        · have h2' : jointDistFast stride w (balanced0 s) (shiftCounts δ (negCounts h0)) ∈ bankS3 s := by
            rw [hfeq, negCounts_shiftCounts, shiftCounts_inv']
            exact h2
          exact hneg_lift d δ h0 h2'
      · rcases (hfd_ok _ ⟨hf, hfm, rfl⟩).2 with h1 | h2
        · have h1' : jointDistFast stride w (balanced0 s) (shiftCounts δ (negCounts h0)) ∈ bankS3 s := by
            rw [hfeq, negCounts_shiftCounts, shiftCounts_inv', negCounts_negCounts]
            exact h1
          exact hneg_lift d δ h0 h1'
        · have h2' : jointDistFast stride w (balanced0 s) (shiftCounts (negDigit δ) h0) ∈ bankS3 s := by
            rw [hfeq, shiftCounts_inv]; exact h2
          exact hpos_lift d (negDigit δ) h0 h2'
    exact ⟨hmem, hs3, hvalid, hvalidS3⟩
  · simp only [hm3, ite_false, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      List.mem_flatMap, List.mem_map, id_eq, List.elem_iff] at hok
    obtain ⟨⟨hgrp_ok, hbank_sub⟩, hs3_sub⟩ := hok
    have horb_mem_simplex : ∀ (a b c : Nat), a + b + c = s → ∀ q ∈ orb6 a b c, q ∈ simplex s := by
      intro a b c htot q hq
      have hq' := List.mem_eraseDups.mp hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (mem_simplex s _ _ _).mpr (by omega)
    have hmem : JointBankForK stride w bankOf s := by
      intro m hm h hh
      obtain ⟨d, rfl⟩ := exists_shift_of_mem_balancedOf hm
      let h0 := shiftCounts (negDigit d) h
      have hh0 : h0 ∈ simplex s := mem_simplex_shiftCounts (negDigit d) hh
      have hshift : shiftCounts d h0 = h := by
        simp only [h0]; have hnn : negDigit (negDigit d) = d := by cases d <;> rfl
        have := shiftCounts_inv (negDigit d) h; rwa [hnn] at this
      rw [← hshift, distJK_shift, ← jointDistFast_eq_enc hs w]
      obtain ⟨⟨a, b, c⟩, hfm, horb⟩ := exists_fundDomain_of_simplex hh0
      have h0_in : h0 ∈ orb6 a b c := by
        apply mem_orb6_of_perm
        rcases horb with ⟨δ, hfeq⟩ | ⟨δ, hfeq⟩ <;> rw [hfeq] <;> cases δ <;> simp [shiftCounts, negCounts]
      exact (hgrp_ok _ ⟨(a, b, c), hfm, rfl⟩).1 _ (List.mem_map.mpr ⟨h0, h0_in, rfl⟩)
    have hvalid : JointBankValid (2 ^ w) (stride * s) (tauOf s) (bankOf s) := by
      intro x hx
      obtain ⟨ds, ⟨⟨a, b, c⟩, hfm, rfl⟩, hxds⟩ := hbank_sub x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxds
      have hqs := horb_mem_simplex a b c ((mem_fundDomain_iff s a b c).mp hfm).1 q hq
      have hqtot : q.1 + q.2.1 + q.2.2 = s := (mem_simplex s q.1 q.2.1 q.2.2).mp hqs
      refine ⟨distJK stride (balanced0 s) q, jointDistFast_eq_enc hs w _ _, ?_, ?_⟩
      · rw [distJK_sum hs, hqtot, balanced0_multinomial]
      · rw [distJK_length, hqtot]
    have hvalidS3 : JointBankValid (2 ^ w) (stride * s) (tauOf s) (bankS3 s) :=
      fun x hx => hvalid x (hs3_sub x hx)
    have hs3 : JointBankS3ForK stride w bankS3 s := by
      intro m hm h hh
      obtain ⟨d, rfl⟩ := exists_shift_of_mem_balancedOf hm
      let h0 := shiftCounts (negDigit d) h
      have hh0 : h0 ∈ simplex s := mem_simplex_shiftCounts (negDigit d) hh
      have hshift : shiftCounts d h0 = h := by
        simp only [h0]; have hnn : negDigit (negDigit d) = d := by cases d <;> rfl
        have := shiftCounts_inv (negDigit d) h; rwa [hnn] at this
      rw [← hshift]
      obtain ⟨⟨a, b, c⟩, hfm, horb⟩ := exists_fundDomain_of_simplex hh0
      obtain ⟨x, hxds, hxs3⟩ := (hgrp_ok _ ⟨(a, b, c), hfm, rfl⟩).2
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxds
      have hq' := List.mem_eraseDups.mp hq
      have hq_rel : (∃ δ : Digit, q = shiftCounts δ h0) ∨ (∃ δ : Digit, q = shiftCounts δ (negCounts h0)) := by
        have hq_from_f : (∃ δ' : Digit, q = shiftCounts δ' (a, b, c)) ∨
            (∃ δ' : Digit, q = shiftCounts δ' (negCounts (a, b, c))) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl ⟨.a, rfl⟩
          · exact Or.inl ⟨.b, rfl⟩
          · exact Or.inl ⟨.c, rfl⟩
          · exact Or.inr ⟨.a, rfl⟩
          · exact Or.inr ⟨.b, rfl⟩
          · exact Or.inr ⟨.c, rfl⟩
        rcases horb with ⟨δ1, h1⟩ | ⟨δ1, h1⟩ <;> rcases hq_from_f with ⟨δ2, h2⟩ | ⟨δ2, h2⟩
        · refine Or.inl ⟨addDigit δ2 (negDigit δ1), ?_⟩
          rw [h2, h1, shiftCounts_add]; congr 1; cases δ1 <;> cases δ2 <;> rfl
        · refine Or.inr ⟨addDigit δ2 δ1, ?_⟩
          rw [h2, h1, negCounts_shiftCounts, shiftCounts_add]; congr 1; cases δ1 <;> cases δ2 <;> rfl
        · refine Or.inr ⟨addDigit δ2 δ1, ?_⟩
          rw [h2, h1, negCounts_shiftCounts, negCounts_negCounts, shiftCounts_add]
          congr 1; cases δ1 <;> cases δ2 <;> rfl
        · refine Or.inl ⟨addDigit δ2 (negDigit δ1), ?_⟩
          rw [h2, h1, shiftCounts_add]; congr 1; cases δ1 <;> cases δ2 <;> rfl
      rcases hq_rel with ⟨δ, rfl⟩ | ⟨δ, rfl⟩
      · exact hpos_lift d δ h0 hxs3
      · exact hneg_lift d δ h0 hxs3
    exact ⟨hmem, hs3, hvalid, hvalidS3⟩

/-- Memory-bounded chunked kernel check for large 2D banks (`s ≥ 21`): verifies a subset `fdChunk`
of `fundDomain s` and confirms that every bank index in `bankIdxs` is produced by `fdChunk`. -/
def jointBankChunkOK (stride w s : Nat) (bank bankS3 : List Nat)
    (fdChunk : List ColorCounts) (bankIdxs : List Nat) : Bool :=
  let m := balanced0 s
  if s % 3 = 0 then
    let pairs := fdChunk.map fun h =>
      let d1 := jointDistFast stride w m h
      let d2 := jointDistFast stride w m (negCounts h)
      (d1, d2)
    let allD := pairs.flatMap fun p => [p.1, p.2]
    pairs.all (fun p => bank.contains p.1 && bank.contains p.2 &&
      (bankS3.contains p.1 || bankS3.contains p.2)) &&
    bankIdxs.all (fun i => allD.contains (bank.getD i 0))
  else
    let groups := fdChunk.map fun (a, b, c) => (orb6 a b c).map (jointDistFast stride w m)
    let allD := groups.flatMap id
    groups.all (fun ds => ds.all (fun x => bank.contains x) && ds.any (fun x => bankS3.contains x)) &&
    bankIdxs.all (fun i => allD.contains (bank.getD i 0))

/-- Assemble `JointBankFactsK` from independent per-chunk `jointBankChunkOK` theorems so each
chunk stays under `~1.5 GB` peak kernel RSS (even for `s = 25`). -/
theorem jointBankFactsK_of_chunks {stride w s : Nat} (hs : 1 ≤ stride)
    {bankS3 bankOf : Nat → List Nat}
    (chunks : List (List ColorCounts × List Nat))
    (hfd_eq : (chunks.flatMap Prod.fst == fundDomain s) = true)
    (hidx_ok : (List.range (bankOf s).length).all
      (fun i => chunks.any fun p => p.2.contains i) = true)
    (hs3_sub : (bankS3 s).all (fun x => (bankOf s).contains x) = true)
    (hchunks : ∀ p ∈ chunks, jointBankChunkOK stride w s (bankOf s) (bankS3 s) p.1 p.2 = true) :
    JointBankFactsK stride w bankS3 bankOf s := by
  have hfd_flat : chunks.flatMap Prod.fst = fundDomain s := beq_iff_eq.mp hfd_eq
  have hmem_fd_iff : ∀ h, h ∈ fundDomain s ↔ ∃ p ∈ chunks, h ∈ p.1 := fun h => by
    rw [← hfd_flat, List.mem_flatMap]
  have hs3_mem : ∀ x ∈ bankS3 s, x ∈ bankOf s := fun x hx =>
    List.elem_iff.mp (List.all_eq_true.mp hs3_sub x hx)
  have hbank_idx : ∀ x ∈ bankOf s, ∃ p ∈ chunks, ∃ i ∈ p.2, (bankOf s).getD i 0 = x := by
    intro x hx
    let i := (bankOf s).idxOf x
    have hi : i < (bankOf s).length := List.idxOf_lt_length_of_mem hx
    have hget : (bankOf s).getD i 0 = x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp [i]
    have h1 := List.all_eq_true.mp hidx_ok i (List.mem_range.mpr hi)
    obtain ⟨p, hp, hpi⟩ := List.any_eq_true.mp h1
    exact ⟨p, hp, i, List.elem_iff.mp hpi, hget⟩
  have hpos_lift : ∀ (d δ : Digit) (h0 : ColorCounts),
      jointDistFast stride w (balanced0 s) (shiftCounts δ h0) ∈ bankS3 s →
      ∃ (sgn : Bool) (δ' : Digit),
        enc (2 ^ w) (distJK stride
          (if sgn then negCounts (shiftCounts d (balanced0 s)) else shiftCounts d (balanced0 s))
          (shiftCounts δ' (if sgn then negCounts (shiftCounts d h0) else shiftCounts d h0))) ∈ bankS3 s := by
    intro d δ h0 hmem'
    refine ⟨false, δ, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    rw [shiftCounts_comm δ d, distJK_shift, ← jointDistFast_eq_enc hs w]
    exact hmem'
  have hneg_lift : ∀ (d δ : Digit) (h0 : ColorCounts),
      jointDistFast stride w (balanced0 s) (shiftCounts δ (negCounts h0)) ∈ bankS3 s →
      ∃ (sgn : Bool) (δ' : Digit),
        enc (2 ^ w) (distJK stride
          (if sgn then negCounts (shiftCounts d (balanced0 s)) else shiftCounts d (balanced0 s))
          (shiftCounts δ' (if sgn then negCounts (shiftCounts d h0) else shiftCounts d h0))) ∈ bankS3 s := by
    intro d δ h0 hmem'
    let δ₀ : Digit := if s % 3 = 2 then .c else .a
    refine ⟨true, addDigit δ₀ δ, ?_⟩
    simp only [ite_true]
    rw [negCounts_shiftCounts, negCounts_shiftCounts, negCounts_balanced0]
    change enc (2 ^ w) (distJK stride
      (shiftCounts (negDigit d) (shiftCounts δ₀ (balanced0 s)))
      (shiftCounts (addDigit δ₀ δ) (shiftCounts (negDigit d) (negCounts h0)))) ∈ bankS3 s
    rw [shiftCounts_add, shiftCounts_add]
    have h1 : addDigit (addDigit δ₀ δ) (negDigit d) = addDigit (addDigit (negDigit d) δ₀) δ := by
      cases δ <;> cases δ₀ <;> cases d <;> rfl
    have h2 : shiftCounts (addDigit (addDigit (negDigit d) δ₀) δ) (negCounts h0) =
        shiftCounts (addDigit (negDigit d) δ₀) (shiftCounts δ (negCounts h0)) :=
      (shiftCounts_add _ _ _).symm
    rw [h1, h2, distJK_shift, ← jointDistFast_eq_enc hs w]
    exact hmem'
  by_cases hm3 : s % 3 = 0
  · have hfd_ok : ∀ h ∈ fundDomain s,
        (jointDistFast stride w (balanced0 s) h ∈ bankOf s ∧
         jointDistFast stride w (balanced0 s) (negCounts h) ∈ bankOf s) ∧
        (jointDistFast stride w (balanced0 s) h ∈ bankS3 s ∨
         jointDistFast stride w (balanced0 s) (negCounts h) ∈ bankS3 s) := by
      intro h hh
      obtain ⟨p, hp, hhp⟩ := (hmem_fd_iff h).mp hh
      have hc := hchunks p hp
      unfold jointBankChunkOK at hc
      simp only [hm3, ite_true, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
        List.mem_map, List.elem_iff] at hc
      exact hc.1 _ ⟨h, hhp, rfl⟩
    have hmem : JointBankForK stride w bankOf s := by
      intro m hm h hh
      obtain ⟨d, rfl⟩ := exists_shift_of_mem_balancedOf hm
      let h0 := shiftCounts (negDigit d) h
      have hh0 : h0 ∈ simplex s := mem_simplex_shiftCounts (negDigit d) hh
      have hshift : shiftCounts d h0 = h := by
        simp only [h0]; have hnn : negDigit (negDigit d) = d := by cases d <;> rfl
        have := shiftCounts_inv (negDigit d) h; rwa [hnn] at this
      rw [← hshift, distJK_shift]
      obtain ⟨hf, hfm, ⟨δ, hfeq⟩ | ⟨δ, hfeq⟩⟩ := exists_fundDomain_of_simplex hh0
      · rw [hfeq, ← shiftCounts_balanced0_mod3 hm3 δ, distJK_shift, ← jointDistFast_eq_enc hs w]
        exact (hfd_ok hf hfm).1.1
      · rw [hfeq, ← shiftCounts_balanced0_mod3 hm3 δ, distJK_shift, ← jointDistFast_eq_enc hs w]
        exact (hfd_ok hf hfm).1.2
    have hvalid : JointBankValid (2 ^ w) (stride * s) (tauOf s) (bankOf s) := by
      intro x hx
      obtain ⟨p, hp, i, hi, hget⟩ := hbank_idx x hx
      have hc := hchunks p hp
      unfold jointBankChunkOK at hc
      simp only [hm3, ite_true, Bool.and_eq_true, List.all_eq_true,
        List.mem_flatMap, List.mem_map, List.elem_iff] at hc
      obtain ⟨qpair, ⟨⟨a, b, c⟩, hfm_p, rfl⟩, hxq⟩ := hc.2 i hi
      rw [hget] at hxq
      have hfm : (a, b, c) ∈ fundDomain s := (hmem_fd_iff _).mpr ⟨p, hp, hfm_p⟩
      have htot := ((mem_fundDomain_iff s a b c).mp hfm).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxq
      rcases hxq with rfl | rfl
      · refine ⟨distJK stride (balanced0 s) (a, b, c), jointDistFast_eq_enc hs w _ _, ?_, ?_⟩
        · rw [distJK_sum hs, htot, balanced0_multinomial]
        · rw [distJK_length, htot]
      · refine ⟨distJK stride (balanced0 s) (negCounts (a, b, c)), jointDistFast_eq_enc hs w _ _, ?_, ?_⟩
        · rw [distJK_sum hs, show (negCounts (a, b, c)).1 + (negCounts (a, b, c)).2.1 +
            (negCounts (a, b, c)).2.2 = s by simp [negCounts]; omega, balanced0_multinomial]
        · rw [distJK_length, show (negCounts (a, b, c)).1 + (negCounts (a, b, c)).2.1 +
            (negCounts (a, b, c)).2.2 = s by simp [negCounts]; omega]
    have hvalidS3 : JointBankValid (2 ^ w) (stride * s) (tauOf s) (bankS3 s) :=
      fun x hx => hvalid x (hs3_mem x hx)
    have hs3 : JointBankS3ForK stride w bankS3 s := by
      intro m hm h hh
      obtain ⟨d, rfl⟩ := exists_shift_of_mem_balancedOf hm
      let h0 := shiftCounts (negDigit d) h
      have hh0 : h0 ∈ simplex s := mem_simplex_shiftCounts (negDigit d) hh
      have hshift : shiftCounts d h0 = h := by
        simp only [h0]; have hnn : negDigit (negDigit d) = d := by cases d <;> rfl
        have := shiftCounts_inv (negDigit d) h; rwa [hnn] at this
      rw [← hshift]
      obtain ⟨hf, hfm, ⟨δ, hfeq⟩ | ⟨δ, hfeq⟩⟩ := exists_fundDomain_of_simplex hh0
      · rcases (hfd_ok hf hfm).2 with h1 | h2
        · have h1' : jointDistFast stride w (balanced0 s) (shiftCounts (negDigit δ) h0) ∈ bankS3 s := by
            rw [hfeq, shiftCounts_inv]; exact h1
          exact hpos_lift d (negDigit δ) h0 h1'
        · have h2' : jointDistFast stride w (balanced0 s) (shiftCounts δ (negCounts h0)) ∈ bankS3 s := by
            rw [hfeq, negCounts_shiftCounts, shiftCounts_inv']; exact h2
          exact hneg_lift d δ h0 h2'
      · rcases (hfd_ok hf hfm).2 with h1 | h2
        · have h1' : jointDistFast stride w (balanced0 s) (shiftCounts δ (negCounts h0)) ∈ bankS3 s := by
            rw [hfeq, negCounts_shiftCounts, shiftCounts_inv', negCounts_negCounts]; exact h1
          exact hneg_lift d δ h0 h1'
        · have h2' : jointDistFast stride w (balanced0 s) (shiftCounts (negDigit δ) h0) ∈ bankS3 s := by
            rw [hfeq, shiftCounts_inv]; exact h2
          exact hpos_lift d (negDigit δ) h0 h2'
    exact ⟨hmem, hs3, hvalid, hvalidS3⟩
  · have hgrp_ok : ∀ a b c, (a, b, c) ∈ fundDomain s →
        (∀ x ∈ (orb6 a b c).map (jointDistFast stride w (balanced0 s)), x ∈ bankOf s) ∧
        (∃ x ∈ (orb6 a b c).map (jointDistFast stride w (balanced0 s)), x ∈ bankS3 s) := by
      intro a b c hfm
      obtain ⟨p, hp, hhp⟩ := (hmem_fd_iff (a, b, c)).mp hfm
      have hc := hchunks p hp
      unfold jointBankChunkOK at hc
      simp only [hm3, ite_false, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
        List.mem_map, List.elem_iff] at hc
      exact hc.1 _ ⟨(a, b, c), hhp, rfl⟩
    have horb_mem_simplex : ∀ (a b c : Nat), a + b + c = s → ∀ q ∈ orb6 a b c, q ∈ simplex s := by
      intro a b c htot q hq
      have hq' := List.mem_eraseDups.mp hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (mem_simplex s _ _ _).mpr (by omega)
    have hmem : JointBankForK stride w bankOf s := by
      intro m hm h hh
      obtain ⟨d, rfl⟩ := exists_shift_of_mem_balancedOf hm
      let h0 := shiftCounts (negDigit d) h
      have hh0 : h0 ∈ simplex s := mem_simplex_shiftCounts (negDigit d) hh
      have hshift : shiftCounts d h0 = h := by
        simp only [h0]; have hnn : negDigit (negDigit d) = d := by cases d <;> rfl
        have := shiftCounts_inv (negDigit d) h; rwa [hnn] at this
      rw [← hshift, distJK_shift, ← jointDistFast_eq_enc hs w]
      obtain ⟨⟨a, b, c⟩, hfm, horb⟩ := exists_fundDomain_of_simplex hh0
      have h0_in : h0 ∈ orb6 a b c := by
        apply mem_orb6_of_perm
        rcases horb with ⟨δ, hfeq⟩ | ⟨δ, hfeq⟩ <;> rw [hfeq] <;> cases δ <;> simp [shiftCounts, negCounts]
      exact (hgrp_ok a b c hfm).1 _ (List.mem_map.mpr ⟨h0, h0_in, rfl⟩)
    have hvalid : JointBankValid (2 ^ w) (stride * s) (tauOf s) (bankOf s) := by
      intro x hx
      obtain ⟨p, hp, i, hi, hget⟩ := hbank_idx x hx
      have hc := hchunks p hp
      unfold jointBankChunkOK at hc
      simp only [hm3, ite_false, Bool.and_eq_true, List.all_eq_true,
        List.mem_flatMap, List.mem_map, id_eq, List.elem_iff] at hc
      obtain ⟨ds, ⟨⟨a, b, c⟩, hfm_p, rfl⟩, hxds⟩ := hc.2 i hi
      rw [hget] at hxds
      have hfm : (a, b, c) ∈ fundDomain s := (hmem_fd_iff _).mpr ⟨p, hp, hfm_p⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxds
      have hqs := horb_mem_simplex a b c ((mem_fundDomain_iff s a b c).mp hfm).1 q hq
      have hqtot : q.1 + q.2.1 + q.2.2 = s := (mem_simplex s q.1 q.2.1 q.2.2).mp hqs
      refine ⟨distJK stride (balanced0 s) q, jointDistFast_eq_enc hs w _ _, ?_, ?_⟩
      · rw [distJK_sum hs, hqtot, balanced0_multinomial]
      · rw [distJK_length, hqtot]
    have hvalidS3 : JointBankValid (2 ^ w) (stride * s) (tauOf s) (bankS3 s) :=
      fun x hx => hvalid x (hs3_mem x hx)
    have hs3 : JointBankS3ForK stride w bankS3 s := by
      intro m hm h hh
      obtain ⟨d, rfl⟩ := exists_shift_of_mem_balancedOf hm
      let h0 := shiftCounts (negDigit d) h
      have hh0 : h0 ∈ simplex s := mem_simplex_shiftCounts (negDigit d) hh
      have hshift : shiftCounts d h0 = h := by
        simp only [h0]; have hnn : negDigit (negDigit d) = d := by cases d <;> rfl
        have := shiftCounts_inv (negDigit d) h; rwa [hnn] at this
      rw [← hshift]
      obtain ⟨⟨a, b, c⟩, hfm, horb⟩ := exists_fundDomain_of_simplex hh0
      obtain ⟨x, hxds, hxs3⟩ := (hgrp_ok a b c hfm).2
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxds
      have hq' := List.mem_eraseDups.mp hq
      have hq_rel : (∃ δ : Digit, q = shiftCounts δ h0) ∨ (∃ δ : Digit, q = shiftCounts δ (negCounts h0)) := by
        have hq_from_f : (∃ δ' : Digit, q = shiftCounts δ' (a, b, c)) ∨
            (∃ δ' : Digit, q = shiftCounts δ' (negCounts (a, b, c))) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl ⟨.a, rfl⟩
          · exact Or.inl ⟨.b, rfl⟩
          · exact Or.inl ⟨.c, rfl⟩
          · exact Or.inr ⟨.a, rfl⟩
          · exact Or.inr ⟨.b, rfl⟩
          · exact Or.inr ⟨.c, rfl⟩
        rcases horb with ⟨δ1, h1⟩ | ⟨δ1, h1⟩ <;> rcases hq_from_f with ⟨δ2, h2⟩ | ⟨δ2, h2⟩
        · refine Or.inl ⟨addDigit δ2 (negDigit δ1), ?_⟩
          rw [h2, h1, shiftCounts_add]; congr 1; cases δ1 <;> cases δ2 <;> rfl
        · refine Or.inr ⟨addDigit δ2 δ1, ?_⟩
          rw [h2, h1, negCounts_shiftCounts, shiftCounts_add]; congr 1; cases δ1 <;> cases δ2 <;> rfl
        · refine Or.inr ⟨addDigit δ2 δ1, ?_⟩
          rw [h2, h1, negCounts_shiftCounts, negCounts_negCounts, shiftCounts_add]
          congr 1; cases δ1 <;> cases δ2 <;> rfl
        · refine Or.inl ⟨addDigit δ2 (negDigit δ1), ?_⟩
          rw [h2, h1, shiftCounts_add]; congr 1; cases δ1 <;> cases δ2 <;> rfl
      rcases hq_rel with ⟨δ, rfl⟩ | ⟨δ, rfl⟩
      · exact hpos_lift d δ h0 hxs3
      · exact hneg_lift d δ h0 hxs3
    exact ⟨hmem, hs3, hvalid, hvalidS3⟩

/-- Symmetry-reduced 1D domain of `simplex s` exploiting `distL_neg` + `distL_shift`:
* `s % 3 = 0`: `S₃`-invariant (`fundDomain s`, 6× smaller);
* `s % 3 = 1`: `b ↔ c` swap-invariant (`c ≤ b`, 2× smaller);
* `s % 3 = 2`: `a ↔ b` swap-invariant (`b ≤ a`, 2× smaller). -/
def sym1DDomain (s : Nat) : List ColorCounts :=
  if s % 3 = 0 then fundDomain s
  else if s % 3 = 1 then
    (List.range (s + 1)).flatMap fun a =>
      (List.range (s - a + 1)).filterMap fun b =>
        let c := s - a - b
        if c ≤ b then some (a, b, c) else none
  else
    (List.range (s + 1)).flatMap fun a =>
      (List.range (min a (s - a) + 1)).map fun b => (a, b, s - a - b)

/-- All symmetry-reduced packed 1D distributions of `balanced0 s` in base `2 ^ w`. -/
def all1DDists (w s : Nat) : List Nat :=
  let m := balanced0 s
  (sym1DDomain s).map fun h => dist1DFast w m h

/-- Single-pass kernel check verifying BOTH 1D `BankFor` and `JointBankValid` for `bank` of size `s`! -/
def bank1DAllOK (w s : Nat) (bank : List Nat) : Bool :=
  let allD := all1DDists w s
  allD.all (fun x => bank.contains x) && bank.all (fun x => allD.contains x)

/-- `k`-parametric 1D bank facts in base `2 ^ w` for block size `s`. -/
structure Bank1DFactsK (w : Nat) (bankOf : Nat → List Nat) (s : Nat) : Prop where
  mem : ∀ m ∈ balancedOf s, ∀ h ∈ simplex s, enc (2 ^ w) (distL m h) ∈ bankOf s
  valid : JointBankValid (2 ^ w) s (tauOf s) (bankOf s)

theorem bank1DFactsK_of_allOK {w s : Nat} {bankOf : Nat → List Nat}
    (hok : bank1DAllOK w s (bankOf s) = true) :
    Bank1DFactsK w bankOf s := by
  simp only [bank1DAllOK, all1DDists, Bool.and_eq_true, List.all_eq_true,
    List.mem_map, List.elem_iff] at hok
  obtain ⟨hsub, hsup⟩ := hok
  have hdom_sub : ∀ h ∈ sym1DDomain s, h ∈ simplex s := by
    intro h hh
    rcases h with ⟨a, b, c⟩
    unfold sym1DDomain at hh
    split at hh
    · exact (mem_simplex s a b c).mpr ((mem_fundDomain_iff s a b c).mp hh).1
    · split at hh
      · simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hh
        rcases hh with ⟨a', ha', b', hb', hc⟩
        by_cases hcb : s - a' - b' ≤ b'
        · simp only [hcb, ite_true, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          exact (mem_simplex s a' b' (s - a' - b')).mpr (by omega)
        · simp [hcb] at hc
      · simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hh
        rcases hh with ⟨a', ha', b', hb', rfl, rfl, rfl⟩
        exact (mem_simplex s a' b' (s - a' - b')).mpr (by omega)
  have hrep : ∀ h ∈ simplex s, ∃ h' ∈ sym1DDomain s, distL (balanced0 s) h = distL (balanced0 s) h' := by
    intro h hh
    have hhr : s % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 by omega) with hm | hm | hm
    · obtain ⟨hf, hfm, ⟨δ, hfeq⟩ | ⟨δ, hfeq⟩⟩ := exists_fundDomain_of_simplex hh
      · refine ⟨hf, by simp [sym1DDomain, hm, hfm], ?_⟩
        rw [hfeq, ← distL_shift (negDigit δ), shiftCounts_inv, shiftCounts_balanced0_mod3 hm]
      · refine ⟨hf, by simp [sym1DDomain, hm, hfm], ?_⟩
        have hnb : negCounts (balanced0 s) = balanced0 s := by simp [negCounts_balanced0, hm, shiftCounts]
        rw [hfeq, ← distL_shift (negDigit δ), shiftCounts_inv, shiftCounts_balanced0_mod3 hm,
          ← hnb, distL_neg, hnb]
    · rcases h with ⟨a, b, c⟩
      have htot : a + b + c = s := (mem_simplex s a b c).mp hh
      have hnb : negCounts (balanced0 s) = balanced0 s := by simp [negCounts_balanced0, hm, shiftCounts]
      by_cases hcb : c ≤ b
      · refine ⟨(a, b, c), ?_, rfl⟩
        simp only [sym1DDomain, hm, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true,
          List.mem_flatMap, List.mem_range, List.mem_filterMap]
        exact ⟨a, by omega, b, by omega, by simp [show s - a - b = c by omega, hcb]⟩
      · refine ⟨(a, c, b), ?_, ?_⟩
        · simp only [sym1DDomain, hm, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true,
            List.mem_flatMap, List.mem_range, List.mem_filterMap]
          exact ⟨a, by omega, c, by omega, by simp [show s - a - c = b by omega, show b ≤ c by omega]⟩
        · rw [← distL_neg, hnb]; rfl
    · rcases h with ⟨a, b, c⟩
      have htot : a + b + c = s := (mem_simplex s a b c).mp hh
      have hsw : shiftCounts .b (negCounts (balanced0 s)) = balanced0 s := by
        simp [balanced0, negCounts, shiftCounts, hm]
      by_cases hba : b ≤ a
      · refine ⟨(a, b, c), ?_, rfl⟩
        simp only [sym1DDomain, hm, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
          ite_false, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
        exact ⟨a, by omega, b, by omega, rfl, rfl, by omega⟩
      · refine ⟨(b, a, c), ?_, ?_⟩
        · simp only [sym1DDomain, hm, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
            ite_false, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
          exact ⟨b, by omega, a, by omega, rfl, rfl, by omega⟩
        · rw [← distL_neg, ← distL_shift .b, hsw]; rfl
  refine ⟨?_, ?_⟩
  · intro m hm h hh
    obtain ⟨d, rfl⟩ := exists_shift_of_mem_balancedOf hm
    let h0 := shiftCounts (negDigit d) h
    have hh0 : h0 ∈ simplex s := mem_simplex_shiftCounts (negDigit d) hh
    have hshift : shiftCounts d h0 = h := by
      simp only [h0]
      have hnn : negDigit (negDigit d) = d := by cases d <;> rfl
      have := shiftCounts_inv (negDigit d) h
      rwa [hnn] at this
    obtain ⟨h', hh', heq⟩ := hrep h0 hh0
    rw [← hshift, distL_shift, heq, ← dist1DFast_eq_enc w]
    exact hsub _ ⟨h', hh', rfl⟩
  · intro x hx
    obtain ⟨h, hh, rfl⟩ := hsup x hx
    have hhs := hdom_sub h hh
    have hhtot : h.1 + h.2.1 + h.2.2 = s := (mem_simplex s h.1 h.2.1 h.2.2).mp hhs
    refine ⟨distL (balanced0 s) h, dist1DFast_eq_enc w _ _, ?_, ?_⟩
    · rw [distL_sum, hhtot, balanced0_multinomial]
    · rw [distL_length, hhtot]

/-- Bridge from `Tokushige7.BankFacts` (`w = 36`) to `Bank1DFactsK 36`. -/
theorem bank1DFactsK_of_bankFacts {bankOf : Nat → List Nat} {s : Nat}
    (hf : Tokushige7.BankFacts bankOf s) :
    Bank1DFactsK 36 bankOf s :=
  ⟨fun m hm h hh => by
    have h1 := hf.mem m hm h hh
    rw [distP_eq] at h1
    exact h1,
   fun x hx => by
    obtain ⟨P, hPenc, hPsum, hPlen⟩ := hf.valid x hx
    exact ⟨P, hPenc, hPsum, hPlen⟩⟩

/-! ## General block-partition joint counting (`count_inJointK`, `count_total_bad_colsK`) -/

/-- `diffCodeK stride` is additive over block labels. -/
theorem diffCodeK_split {κ : Type} [DecidableEq κ] (stride : Nat) (K : κ)
    (cols : List (κ × Digit)) (w : List Digit) :
    diffCodeK stride (cols.map Prod.snd) w =
      diffCodeK stride (esub K cols) (selectT (kindMask K cols) w) +
      diffCodeK stride ((others K cols).map Prod.snd) (selectF (kindMask K cols) w) := by
  unfold diffCodeK wordCounts
  simp only [difference_mass, pairMass_split _ K cols w]
  rw [Nat.mul_add]
  omega

/-- Words of a product set with a prescribed `stride`-packed joint difference code. -/
def inJointK {κ : Type} [DecidableEq κ] (stride : Nat) (ks : List κ) (m : κ → ColorCounts)
    (code : Nat) (cols : List (κ × Digit)) (w : List Digit) : Bool :=
  ks.all (fun K => decide (wordCounts (selectT (kindMask K cols) w) = m K)) &&
    decide (diffCodeK stride (cols.map Prod.snd) w = code)

/-- **Counting by `stride`-packed joint difference code** over any labelled partition `cols`. -/
theorem count_inJointK {κ : Type} [DecidableEq κ] {stride : Nat} (hs : 1 ≤ stride) :
    ∀ (ks : List κ), ks.Nodup → ∀ (cols : List (κ × Digit)),
    (∀ c ∈ cols, c.1 ∈ ks) → ∀ (m : κ → ColorCounts) (code : Nat),
    count (inJointK stride ks m code cols) (words cols.length) =
      (convNest (ks.map fun K => distJK stride (m K) (wordCounts (esub K cols)))).getD code 0
  | [], _, [], _, m, code => by
    cases code <;> simp [inJointK, words, TernaryCover.count, diffCodeK, convNest, wordCounts,
      tally, bit, differenceWord]
  | [], _, c :: _, hcols, _, _ => absurd (hcols c List.mem_cons_self) (by simp)
  | K :: ks, hnd, cols, hcols, m, code => by
    have hK : K ∉ ks := (List.nodup_cons.mp hnd).1
    have hnd' := (List.nodup_cons.mp hnd).2
    have hne : ∀ K' ∈ ks, K' ≠ K := fun K' hK' e => hK (e ▸ hK')
    have hcols' : ∀ c ∈ others K cols, c.1 ∈ ks := by
      intro c hc
      obtain ⟨h1, h2⟩ := mem_others hc
      rcases List.mem_cons.mp (hcols c h1) with h | h
      · exact absurd h h2
      · exact h
    have hsplit : ∀ w ∈ words cols.length, inJointK stride (K :: ks) m code cols w =
        (decide (wordCounts (selectT (kindMask K cols) w) = m K) &&
          (decide (diffCodeK stride (esub K cols) (selectT (kindMask K cols) w) ≤ code) &&
          inJointK stride ks m (code - diffCodeK stride (esub K cols) (selectT (kindMask K cols) w))
            (others K cols) (selectF (kindMask K cols) w))) := by
      intro w _
      have hall : (ks.all fun K' => decide (wordCounts (selectT (kindMask K' (others K cols))
          (selectF (kindMask K cols) w)) = m K')) =
          ks.all fun K' => decide (wordCounts (selectT (kindMask K' cols) w) = m K') :=
        all_congr_mem fun K' hK' => by rw [select_others (hne K' hK') cols w]
      have hagree : decide (diffCodeK stride (cols.map Prod.snd) w = code) =
          decide (diffCodeK stride (esub K cols) (selectT (kindMask K cols) w) ≤ code ∧
            diffCodeK stride ((others K cols).map Prod.snd) (selectF (kindMask K cols) w) =
              code - diffCodeK stride (esub K cols) (selectT (kindMask K cols) w)) := by
        have he := diffCodeK_split stride K cols w
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · intro h
          have hle : diffCodeK stride (esub K cols) (selectT (kindMask K cols) w) ≤ code := by omega
          exact ⟨hle, by omega⟩
        · intro h
          omega
      simp only [inJointK, List.all_cons, hall, hagree, Bool.and_assoc]
      by_cases h : diffCodeK stride (esub K cols) (selectT (kindMask K cols) w) ≤ code <;>
        simp_all [Bool.and_left_comm, decide_eq_false_iff_not]
    rw [count_congr_mem hsplit, ← kindMask_length K cols]
    rw [count_interleave (kindMask K cols) (fun u v => decide (wordCounts u = m K) &&
      (decide (diffCodeK stride (esub K cols) u ≤ code) &&
      inJointK stride ks m (code - diffCodeK stride (esub K cols) u) (others K cols) v)),
      nTrue_kindMask, nFalse_kindMask]
    simp only [count_and_const]
    have ih := fun t => count_inJointK hs ks hnd' (others K cols) hcols' m t
    simp only [ih]
    rw [map_congr_mem (fun K' hK' => by rw [esub_others (hne K' hK') cols])]
    have hreg := weighted_regroup (fun u => decide (wordCounts u = m K) &&
      decide (diffCodeK stride (esub K cols) u ≤ code)) (diffCodeK stride (esub K cols))
      (fun k => getDSub (convNest (ks.map fun K' => distJK stride (m K') (wordCounts (esub K' cols))))
        code k)
      (stride * (esub K cols).length + 1) (words (esub K cols).length) (fun u hu =>
        diffCodeK_lt hs _ _ ((mem_words_iff_length u _).mp hu).symm)
    have hfun : weighted (fun u => bit (decide (wordCounts u = m K)) *
        (bit (decide (diffCodeK stride (esub K cols) u ≤ code)) *
          (convNest (ks.map fun K' => distJK stride (m K') (wordCounts (esub K' cols)))).getD
            (code - diffCodeK stride (esub K cols) u) 0)) (words (esub K cols).length) =
        weighted (fun u => bit (decide (wordCounts u = m K) &&
          decide (diffCodeK stride (esub K cols) u ≤ code)) *
          getDSub (convNest (ks.map fun K' => distJK stride (m K') (wordCounts (esub K' cols)))) code
            (diffCodeK stride (esub K cols) u)) (words (esub K cols).length) := by
      apply weighted_congr
      intro u _
      by_cases hg : diffCodeK stride (esub K cols) u ≤ code <;> simp [getDSub, hg, bit]
    rw [hfun, hreg]
    simp only [List.map_cons, convNest]
    rw [getD_conv, distJK_wordCounts, shiftCoeff_range]
    apply sumTo_congr
    intro k
    by_cases hk : k ≤ code
    · simp only [getDSub, hk, ite_true]
      intro _
      have hc : count (fun u => decide (wordCounts u = m K) &&
          decide (diffCodeK stride (esub K cols) u ≤ code) &&
          decide (diffCodeK stride (esub K cols) u = k)) (words (esub K cols).length) =
          count (fun u => decide (wordCounts u = m K) &&
            decide (diffCodeK stride (esub K cols) u = k)) (words (esub K cols).length) := by
        apply count_congr_mem
        intro u _
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, by omega⟩, h.2⟩
      exact congrArg (fun n => n * (convNest (ks.map fun K' =>
        distJK stride (m K') (wordCounts (esub K' cols)))).getD (code - k) 0) hc
    · intro _
      simp only [getDSub, hk, ite_false, Nat.mul_zero]

/-- The `stride`-packed joint distribution over the nine labelled blocks. -/
def jointColsK (stride : Nat) (m : Fin 9 → ColorCounts) (cs : List (Fin 9 × Digit)) : List Nat :=
  convNest ((List.finRange 9).map fun t => distJK stride (m t) (wordCounts (esub t cs)))

theorem jointColsK_length (stride : Nat) (cs : List (Fin 9 × Digit)) (m : Fin 9 → ColorCounts) :
    (jointColsK stride m cs).length = stride * cs.length + 1 := by
  have hnil : ∀ D ∈ (List.finRange 9).map
      (fun t => distJK stride (m t) (wordCounts (esub t cs))), D ≠ [] := by
    intro D hD
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hD
    simp [distJK]
  unfold jointColsK
  rw [convNest_length _ hnil]
  simp only [List.map_map]
  rw [show (fun D : List Nat => D.length - 1) ∘
      (fun t : Fin 9 => distJK stride (m t) (wordCounts (esub t cs))) =
      (fun t => stride * (esub t cs).length) by
    funext t
    simp [distJK_length, wordCounts_total]]
  rw [sum9_eq_map]
  have hsum := sum9_esub_length cs
  have hmul : sum9 (fun t => stride * (esub t cs).length) =
      stride * sum9 (fun t => (esub t cs).length) := by
    simp only [sum9, Nat.mul_add]
  rw [hmul, hsum]

theorem count_jointColsK {stride : Nat} (hs : 1 ≤ stride) (cs : List (Fin 9 × Digit))
    (m : Fin 9 → ColorCounts) (code : Nat) :
    count (fun w => inS (cs.map Prod.fst) m w &&
      decide (diffCodeK stride (cs.map Prod.snd) w = code)) (words cs.length) =
        (jointColsK stride m cs).getD code 0 := by
  unfold jointColsK
  rw [← count_inJointK hs (List.finRange 9) nodup_finRange9 cs
    (fun c _ => List.mem_finRange c.1) m code]
  congr 1
  funext w
  simp only [inS, inJointK, kindMask_map]

/-- Window weight vector for 2D joint code `code ∈ 0..stride * (3*k+1)` at window `r` (`i = r + 4`). -/
def winWK (k stride r : Nat) : List Nat :=
  let n := 3 * k + 1
  let i := r + 4
  (List.range (stride * n + 1)).map fun code =>
    TernaryBands.bad (k + 1 - i) (k + i) (code / stride) (code % stride)
      (n - code / stride - code % stride)

theorem winWK_length (k stride r : Nat) : (winWK k stride r).length = stride * (3 * k + 1) + 1 := by
  simp [winWK]

theorem winWK_getD (k stride r code : Nat) (hc : code < stride * (3 * k + 1) + 1) :
    (winWK k stride r).getD code 0 =
      TernaryBands.bad (k + 1 - (r + 4)) (k + (r + 4)) (code / stride) (code % stride)
        (3 * k + 1 - code / stride - code % stride) := by
  unfold winWK
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
    Option.map_some, Option.getD_some]

theorem winWK_lt (k stride r w : Nat) (hw : 1 ≤ w) : ∀ x ∈ winWK k stride r, x < 2 ^ w := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨code, _, rfl⟩
  have h1 := bad_le_one (k + 1 - (r + 4)) (k + (r + 4)) (code / stride) (code % stride)
    (3 * k + 1 - code / stride - code % stride)
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  omega

/-- Reversed packed window kernel for 2D window `r`. -/
def win2DKernel (k stride w r : Nat) : Nat := RstarOf (2 ^ w) (winWK k stride r)

/-- Linear-time `O(L)` evaluator for `RstarOf (2 ^ w) G` avoiding `O(L^2)` `List.getD`. -/
def encRevFast (w : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc => encRevFast w ds ((acc <<< w) + d)

theorem enc_append (B : Nat) : ∀ (A C : List Nat), enc B (A ++ C) = enc B A + enc B C * B ^ A.length
  | [], C => by simp [enc]
  | a :: as, C => by
    simp only [List.cons_append, enc, enc_append B as C, List.length_cons, Nat.pow_succ',
      Nat.mul_add, Nat.mul_left_comm B _ (B ^ as.length)]
    omega

theorem encRevFast_eq (w : Nat) : ∀ (G : List Nat) (acc : Nat),
    encRevFast w G acc = enc (2 ^ w) G.reverse + acc * (2 ^ w) ^ G.length
  | [], acc => by simp [encRevFast, enc]
  | d :: ds, acc => by
    simp only [encRevFast, encRevFast_eq w ds, List.reverse_cons, enc_append, enc,
      Nat.mul_zero, Nat.add_zero, List.length_reverse, List.length_cons, Nat.pow_succ',
      Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc]
    omega

theorem reverse_eq_range_getD (G : List Nat) :
    G.reverse = (List.range G.length).map fun u => G.getD (G.length - 1 - u) 0 := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range]
    have hlt : G.length - 1 - i < G.length := by simp at hi1; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

theorem encRevFast_zero_eq_RstarOf (w : Nat) (G : List Nat) :
    encRevFast w G 0 = RstarOf (2 ^ w) G := by
  rw [encRevFast_eq, Nat.zero_mul, Nat.add_zero, reverse_eq_range_getD]
  rfl

/-- Direct `O(L)` evaluator for `win2DKernel k stride w r`. -/
def win2DKernelFast (k stride w r : Nat) : Nat := encRevFast w (winWK k stride r) 0

theorem win2DKernelFast_eq (k stride w r : Nat) :
    win2DKernelFast k stride w r = win2DKernel k stride w r :=
  encRevFast_zero_eq_RstarOf w (winWK k stride r)

/-- Direct `O(N)` evaluator for `RstarOf (2 ^ w) (win1DKernel k r)`. -/
def win1DKernelFast (k w r : Nat) : Nat := encRevFast w (win1DKernel k r) 0

theorem win1DKernelFast_eq (k w r : Nat) :
    win1DKernelFast k w r = RstarOf (2 ^ w) (win1DKernel k r) :=
  encRevFast_zero_eq_RstarOf w (win1DKernel k r)

theorem bad_diffCodeK (k stride i : Nat) (hstr : 3 * k + 1 < stride) (e w : Word)
    (hew : e.length = w.length) (he : e.length = 3 * k + 1) :
    TernaryBands.bad (k + 1 - i) (k + i)
      ((diffCodeK stride e w) / stride) ((diffCodeK stride e w) % stride)
      (3 * k + 1 - (diffCodeK stride e w) / stride - (diffCodeK stride e w) % stride) =
      bit (badWord k i e w) := by
  have ht := wordCounts_total (differenceWord e w)
  rw [difference_length e w hew, he] at ht
  have hy : (wordCounts (differenceWord e w)).2.1 < stride := by omega
  have hpos : 0 < stride := by omega
  have hd1 : (diffCodeK stride e w) / stride = (wordCounts (differenceWord e w)).1 := by
    unfold diffCodeK
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hy, Nat.add_zero]
  have hd2 : (diffCodeK stride e w) % stride = (wordCounts (differenceWord e w)).2.1 := by
    unfold diffCodeK
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  rw [hd1, hd2, show 3 * k + 1 - (wordCounts (differenceWord e w)).1 -
    (wordCounts (differenceWord e w)).2.1 = (wordCounts (differenceWord e w)).2.2 by omega]
  exact bad_bit_good k i _ _ _

/-- **Exact 2D bad-word count equals inner product with `winWK`** for ANY `cs : List (Fin 9 × Digit)`. -/
theorem count_total_bad_colsK (k stride r : Nat) (hstr : 3 * k + 1 < stride)
    (cs : List (Fin 9 × Digit)) (m : Fin 9 → ColorCounts) (hcs : cs.length = 3 * k + 1) :
    count (fun w => inS (cs.map Prod.fst) m w && badWord k (r + 4) (cs.map Prod.snd) w)
      (words (3 * k + 1)) =
      ip (stride * (3 * k + 1) + 1) (jointColsK stride m cs) (winWK k stride r) := by
  have hs : 1 ≤ stride := by omega
  have hlen : (cs.map Prod.snd).length = 3 * k + 1 := by simpa using hcs
  calc
    count (fun w => inS (cs.map Prod.fst) m w && badWord k (r + 4) (cs.map Prod.snd) w)
        (words (3 * k + 1)) =
      weighted (fun w => bit (inS (cs.map Prod.fst) m w) *
        TernaryBands.bad (k + 1 - (r + 4)) (k + (r + 4))
          ((diffCodeK stride (cs.map Prod.snd) w) / stride)
          ((diffCodeK stride (cs.map Prod.snd) w) % stride)
          (3 * k + 1 - (diffCodeK stride (cs.map Prod.snd) w) / stride -
            (diffCodeK stride (cs.map Prod.snd) w) % stride)) (words (3 * k + 1)) := by
      rw [count_eq_weighted]
      apply weighted_congr
      intro w hw
      have hwlen : w.length = 3 * k + 1 := (mem_words_iff_length w _).mp hw
      rw [bad_diffCodeK k stride (r + 4) hstr (cs.map Prod.snd) w (by rw [hlen, hwlen]) hlen]
      cases inS (cs.map Prod.fst) m w <;> cases badWord k (r + 4) (cs.map Prod.snd) w <;> simp [bit]
    _ = sumTo (fun code => count (fun w =>
          inS (cs.map Prod.fst) m w && decide (diffCodeK stride (cs.map Prod.snd) w = code))
            (words (3 * k + 1)) *
          TernaryBands.bad (k + 1 - (r + 4)) (k + (r + 4)) (code / stride) (code % stride)
            (3 * k + 1 - code / stride - code % stride)) (stride * (3 * k + 1) + 1) := by
      exact weighted_regroup (fun w => inS (cs.map Prod.fst) m w)
        (diffCodeK stride (cs.map Prod.snd))
        (fun code => TernaryBands.bad (k + 1 - (r + 4)) (k + (r + 4)) (code / stride) (code % stride)
          (3 * k + 1 - code / stride - code % stride))
        (stride * (3 * k + 1) + 1) (words (3 * k + 1)) (fun w hw => by
          have hwlen : w.length = 3 * k + 1 := (mem_words_iff_length w _).mp hw
          have hlt := diffCodeK_lt hs (cs.map Prod.snd) w (by rw [hlen, hwlen])
          rwa [hlen] at hlt)
    _ = ip (stride * (3 * k + 1) + 1) (jointColsK stride m cs) (winWK k stride r) := by
      unfold ip
      apply sumTo_congr
      intro code hc
      rw [winWK_getD k stride r code hc, ← hcs, count_jointColsK hs cs m code]

/-! ## Shared-DAG adjoint upper envelopes (`EnvSuffixOK`) & fast BnB (`bnbFast`) -/

theorem forall2_length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Forall2 R xs ys → xs.length = ys.length
  | _, _, Forall2.nil => rfl
  | _, _, Forall2.cons _ h => congrArg Nat.succ (forall2_length_eq h)

theorem forall2_imp {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {xs : List α} {ys : List β}, Forall2 R xs ys → Forall2 S xs ys
  | _, _, Forall2.nil => Forall2.nil
  | _, _, Forall2.cons hr h => Forall2.cons (hRS _ _ hr) (forall2_imp hRS h)

/-- A verified suffix envelope node in a shared DAG: `R` is valid at `(pref + 1, M)`,
dominates every completion `Ps` of `suf` starting from any prefix `Q` of length `≤ pref + 1`,
and every completion `Ps` has total mass `M`. -/
def EnvSuffixOK (w L Rfinal : Nat) (degOf tauOf : Nat → Nat) (bankOf : Nat → List Nat)
    (suf : List Nat) (pref M R : Nat) : Prop :=
  envValid w (pref + 1) M R = true ∧
  (∀ (Q : List Nat) (Ps : List (List Nat)),
    Q.length ≤ pref + 1 →
    Forall2 (fun s P => enc (2 ^ w) P ∈ bankOf s ∧ P.length = degOf s + 1 ∧ P.sum = tauOf s) suf Ps →
    ip (L + 1) (convNest (Q :: Ps)) (vecOfR w (L + 1) Rfinal) ≤
      ip (pref + 1) Q (vecOfR w (pref + 1) R)) ∧
  (∀ (Ps : List (List Nat)),
    Forall2 (fun s P => enc (2 ^ w) P ∈ bankOf s ∧ P.length = degOf s + 1 ∧ P.sum = tauOf s) suf Ps →
    (convNest Ps).sum = M)

/-- Base node of the suffix DAG: empty suffix, envelope `Rfinal` at `(L, 1)`. -/
theorem envSuffixOK_nil {w L Rfinal : Nat} {degOf tauOf : Nat → Nat} {bankOf : Nat → List Nat}
    (hv : envValid w (L + 1) 1 Rfinal = true) :
    EnvSuffixOK w L Rfinal degOf tauOf bankOf [] L 1 Rfinal := by
  refine ⟨hv, ?_, ?_⟩
  · intro Q Ps _ hPs
    cases hPs
    rw [ip_congr_left (D₂ := Q) (fun c _ => by simp only [convNest]; exact getD_conv_one_right Q c)]
    exact Nat.le_refl _
  · intro Ps hPs
    cases hPs
    simp [convNest]

/-- Inductive step of the suffix DAG: prepend block size `s` via one kernel `envStepOK` check. -/
theorem envSuffixOK_cons {w L Rfinal s pref Mnext R Rnext : Nat}
    {degOf tauOf : Nat → Nat} {bankOf : Nat → List Nat} {tail : List Nat}
    (hw : 1 ≤ w)
    (htail : EnvSuffixOK w L Rfinal degOf tauOf bankOf tail (pref + degOf s) Mnext Rnext)
    (hstep : envStepOK w (degOf s) (tauOf s) pref Mnext R Rnext (bankOf s) = true) :
    EnvSuffixOK w L Rfinal degOf tauOf bankOf (s :: tail) pref (tauOf s * Mnext) R := by
  have hvR : envValid w (pref + 1) (tauOf s * Mnext) R = true := by
    simp only [envStepOK, Bool.and_eq_true] at hstep
    exact hstep.1
  refine ⟨hvR, ?_, ?_⟩
  · intro Q Ps hQlen hPs
    cases hPs with
    | cons hP htailPs =>
      rename_i P Ps'
      have hQPlen : (conv Q P).length ≤ pref + degOf s + 1 := by
        by_cases hQnil : Q = []
        · subst hQnil; simp [conv]
        · have hPnil : P ≠ [] := by intro h; rw [h] at hP; simp at hP
          rw [conv_length Q P hQnil hPnil, hP.2.1]; omega
      have h1 := htail.2.1 (conv Q P) Ps' hQPlen htailPs
      rw [ip_congr_left (D₂ := convNest (conv Q P :: Ps')) (fun c _ => by
        simp only [convNest]; exact getD_conv_assoc Q P (convNest Ps') c)]
      exact Nat.le_trans h1 (envStepOK_sound hw htail.1 hstep hQlen hP.1 hP.2.1 hP.2.2)
  · intro Ps hPs
    cases hPs with
    | cons hP htailPs =>
      rw [convNest, sum_conv, hP.2.2, htail.2.2 _ htailPs]

/-- Evaluate `ip (pref + 1) Q (vecOfR w (pref + 1) R)` via `((enc (2^w) Q * R) >>> (w * pref)) &&& (2^w - 1)`. -/
theorem ip_vecOfR_eq_land {w pref M : Nat} (hw : 1 ≤ w) {R : Nat}
    (hv : envValid w (pref + 1) M R = true) (hMpos : 1 ≤ M)
    {Q : List Nat} (hQlen : Q.length ≤ pref + 1) (hQM : Q.sum * M < 2 ^ w) :
    ip (pref + 1) Q (vecOfR w (pref + 1) R) =
      (((enc (2 ^ w) Q * R) >>> (w * pref)) &&& (2 ^ w - 1)) := by
  have hf := envValid_facts hw hv
  have hB2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hHlt : 2 ^ (w - 1) < 2 ^ w := by
    have := two_pow_eq_two_mul_half w hw
    have := Nat.two_pow_pos (w - 1)
    omega
  have hQdig : ∀ d ∈ Q, d < 2 ^ w := fun d hd => by
    have h1 := le_sum_of_mem hd
    have h2 : Q.sum ≤ Q.sum * M := Nat.le_mul_of_pos_right _ hMpos
    omega
  have hEdig : ∀ e ∈ vecOfR w (pref + 1) R, e < 2 ^ w := fun e he => by
    have hi := List.idxOf_lt_length_of_mem he
    have hget : (vecOfR w (pref + 1) R).getD ((vecOfR w (pref + 1) R).idxOf e) 0 = e := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
    rw [vecOfR_length] at hi
    have := hf.2.2.2.1 ((vecOfR w (pref + 1) R).idxOf e) hi
    rw [hget] at this
    exact Nat.lt_trans (Nat.lt_of_le_of_lt this hf.1) hHlt
  have hcorr := corr_enc w Q (vecOfR w (pref + 1) R) hB2 hEdig
    (by rw [vecOfR_length]; exact hQlen) hQdig (fun j _ => by
      have hle' := getD_conv_rev_le M Q (vecOfR w (pref + 1) R) (fun i => by
        rw [vecOfR_getD]
        split
        · next hi => exact hf.2.2.1 (pref + 1 - 1 - i) (by omega)
        · exact Nat.zero_le _) j
      rw [Nat.mul_comm] at hle'
      exact Nat.lt_of_le_of_lt hle' hQM)
  have hcorr_eq : corrP w (vecOfR w (pref + 1) R) (enc (2 ^ w) Q) =
      ((enc (2 ^ w) Q * R) >>> (w * pref)) % 2 ^ w := by
    unfold corrP
    rw [hf.2.2.2.2, vecOfR_length, Nat.add_sub_cancel]
  rw [Nat.and_two_pow_sub_one_eq_mod, ← hcorr_eq]
  simpa [ip, vecOfR_length] using hcorr.symm

/-- **Zero-branch root check** (no `R₀` literal or `envStepOK` at `t = 0` needed!): checks every
`x ∈ bankRoot` directly against `R1` at shift `w * degHead`. -/
def rootBoundOK (w degHead bound R1 : Nat) (bankRoot : List Nat) : Bool :=
  let shift := w * degHead
  let mask := 2 ^ w - 1
  bankRoot.all fun x => Nat.ble (((x * R1) >>> shift) &&& mask) bound

/-- **Zero-branch soundness** (works for BOTH 2D `S₃` root and 1D root!): given `EnvSuffixOK` on
`tail` and `rootBoundOK` on `head`, every completion `(P₀ :: Ps)` has `ip ≤ bound`. -/
theorem rootBoundOK_sound {w L Rfinal head Mtail R1 bound : Nat}
    {degOf tauOf : Nat → Nat} {bankOf : Nat → List Nat} {tail : List Nat} {bankRoot : List Nat}
    (hw : 1 ≤ w)
    (htail : EnvSuffixOK w L Rfinal degOf tauOf bankOf tail (degOf head) Mtail R1)
    (hMpos : 1 ≤ Mtail) (hMlt : tauOf head * Mtail < 2 ^ w)
    (hroot : rootBoundOK w (degOf head) bound R1 bankRoot = true)
    {P0 : List Nat} {Ps : List (List Nat)}
    (hP0 : enc (2 ^ w) P0 ∈ bankRoot ∧ P0.length = degOf head + 1 ∧ P0.sum = tauOf head)
    (hPs : Forall2 (fun s P => enc (2 ^ w) P ∈ bankOf s ∧ P.length = degOf s + 1 ∧ P.sum = tauOf s)
      tail Ps) :
    ip (L + 1) (convNest (P0 :: Ps)) (vecOfR w (L + 1) Rfinal) ≤ bound := by
  have h1 := htail.2.1 P0 Ps (by rw [hP0.2.1]; exact Nat.le_refl _) hPs
  have h2 := ip_vecOfR_eq_land hw htail.1 hMpos (by rw [hP0.2.1]; exact Nat.le_refl _)
    (by rw [hP0.2.2]; exact hMlt)
  simp only [rootBoundOK, List.all_eq_true] at hroot
  have hble := hroot (enc (2 ^ w) P0) hP0.1
  have hle : (((enc (2 ^ w) P0 * R1) >>> (w * degOf head)) &&& (2 ^ w - 1)) ≤ bound :=
    of_decide_eq_true hble
  exact Nat.le_trans h1 (h2 ▸ hle)

/-- Proof-carrying DAG chain linking a branch-and-bound level list to already-proved `EnvSuffixOK`
theorems (zero `envChainOK` re-evaluation in the kernel!). -/
inductive EnvDAGChain (w L Rfinal : Nat) (degOf tauOf : Nat → Nat) (bankOf : Nat → List Nat) :
    List Nat → Nat → Nat → List (Bool × Nat × List Nat × Nat) → Prop
  | nil : EnvDAGChain w L Rfinal degOf tauOf bankOf [] L 1 []
  | cons {s pref Mnext Rnext : Nat} {tail : List Nat} {isNew : Bool} {bnk : List Nat}
      {rest : List (Bool × Nat × List Nat × Nat)}
      (hsuf : EnvSuffixOK w L Rfinal degOf tauOf bankOf tail (pref + degOf s) Mnext Rnext)
      (hMpos : 1 ≤ Mnext)
      (hrest : EnvDAGChain w L Rfinal degOf tauOf bankOf tail (pref + degOf s) Mnext rest) :
      EnvDAGChain w L Rfinal degOf tauOf bankOf (s :: tail) pref (tauOf s * Mnext)
        ((isNew, w * (pref + degOf s), bnk, Rnext) :: rest)

/-- **Fast kernel branch-and-bound DFS** using precomputed `mask = 2^w - 1`, precomputed
`shift = w * prefNext`, bitwise `&&& mask`, and leaf shortcut (no redundant `1 * x` or tail call). -/
def bnbFast (mask bound : Nat) : List (Bool × Nat × List Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | [(isNew, shift, bnk, Rnext)], prev, q =>
    bnk.all fun x =>
      if Nat.ble (if isNew then 0 else prev) x then
        Nat.ble (((q * x * Rnext) >>> shift) &&& mask) bound
      else true
  | (isNew, shift, bnk, Rnext) :: rest, prev, q =>
    bnk.all fun x =>
      if Nat.ble (if isNew then 0 else prev) x then
        let qx := q * x
        if Nat.ble (((qx * Rnext) >>> shift) &&& mask) bound then true
        else bnbFast mask bound rest x qx
      else true

/-- Selection predicate matching `bnbFast` levels. -/
def SelK : List (Bool × Nat × List Nat × Nat) → Nat → List Nat → Prop
  | [], _, [] => True
  | (isNew, _, bnk, _) :: rest, prev, x :: xs =>
    x ∈ bnk ∧ (if isNew then 0 else prev) ≤ x ∧ SelK rest x xs
  | _, _, _ => False

theorem bnbFast_sound_go {w L Rfinal bound : Nat} {degOf tauOf : Nat → Nat}
    {bankOf : Nat → List Nat} (hw : 1 ≤ w) :
    ∀ {sizes : List Nat} {pref M prev : Nat} {lvls : List (Bool × Nat × List Nat × Nat)}
      {Q : List Nat} {Ps : List (List Nat)},
      EnvDAGChain w L Rfinal degOf tauOf bankOf sizes pref M lvls →
      Q.length ≤ pref + 1 →
      Q.sum * M < 2 ^ w →
      Forall2 (fun s P => P.length = degOf s + 1 ∧ P.sum = tauOf s) sizes Ps →
      Forall2 (fun s P => enc (2 ^ w) P ∈ bankOf s) sizes.tail Ps.tail →
      SelK lvls prev (Ps.map (enc (2 ^ w))) →
      bnbFast (2 ^ w - 1) bound lvls prev (enc (2 ^ w) Q) = true →
      ip (L + 1) (convNest (Q :: Ps)) (vecOfR w (L + 1) Rfinal) ≤ bound
  | _, _, _, _, _, Q, Ps, .nil, _, _, _, _, _, hbnb => by simp [bnbFast] at hbnb
  | _, pref, _, prev, _, Q, Ps, @EnvDAGChain.cons _ _ _ _ _ _ s _ Mnext Rnext tail isNew bnk rest
      hsuf hMpos hrest, hQlen, hQM, hlenPs, hmemTail, hsel, hbnb => by
    cases Ps with
    | nil => cases hlenPs
    | cons P Ps' =>
      cases hlenPs with
      | cons hP hlenPs' =>
        simp only [List.map_cons, SelK] at hsel
        rcases hsel with ⟨hxmem, hxprev, hsel'⟩
        have hQP_len : (conv Q P).length ≤ pref + degOf s + 1 := by
          by_cases hQnil : Q = []
          · subst hQnil; simp [conv]
          · have hPnil : P ≠ [] := by intro h; rw [h] at hP; simp at hP
            rw [conv_length Q P hQnil hPnil, hP.1]; omega
        have hQPM : (conv Q P).sum * Mnext < 2 ^ w := by
          rw [sum_conv, hP.2, Nat.mul_assoc]; exact hQM
        have hconv_eq : enc (2 ^ w) Q * enc (2 ^ w) P = enc (2 ^ w) (conv Q P) :=
          (enc_conv (2 ^ w) P Q).symm
        have htailForall : Forall2
            (fun s' P' => enc (2 ^ w) P' ∈ bankOf s' ∧ P'.length = degOf s' + 1 ∧ P'.sum = tauOf s')
            tail Ps' := by
          simp only [List.tail_cons] at hmemTail
          clear hbnb hsel' hrest hsuf hconv_eq hQPM hQP_len hxprev hxmem hQlen hQM hP
          induction hmemTail with
          | nil => cases hlenPs'; exact Forall2.nil
          | cons hm _ ih =>
            cases hlenPs' with
            | cons hl hl' => exact Forall2.cons ⟨hm, hl⟩ (ih hl')
        have hstep_ip : ip (L + 1) (convNest (Q :: P :: Ps')) (vecOfR w (L + 1) Rfinal) ≤
            (((enc (2 ^ w) Q * enc (2 ^ w) P * Rnext) >>> (w * (pref + degOf s))) &&& (2 ^ w - 1)) := by
          rw [ip_congr_left (D₂ := convNest (conv Q P :: Ps')) (fun c _ => by
            simp only [convNest]; exact getD_conv_assoc Q P (convNest Ps') c)]
          rw [hconv_eq, ← ip_vecOfR_eq_land hw hsuf.1 hMpos hQP_len hQPM]
          exact hsuf.2.1 (conv Q P) Ps' hQP_len htailForall
        have hble : Nat.ble (if isNew then 0 else prev) (enc (2 ^ w) P) = true :=
          decide_eq_true hxprev
        cases rest with
        | nil =>
          simp only [bnbFast, List.all_eq_true] at hbnb
          have hx := hbnb (enc (2 ^ w) P) hxmem
          simp only [hble, ite_true] at hx
          exact Nat.le_trans hstep_ip (of_decide_eq_true hx)
        | cons r0 rs =>
          simp only [bnbFast, List.all_eq_true] at hbnb
          have hx := hbnb (enc (2 ^ w) P) hxmem
          simp only [hble, ite_true] at hx
          by_cases hprune : Nat.ble (((enc (2 ^ w) Q * enc (2 ^ w) P * Rnext) >>>
              (w * (pref + degOf s))) &&& (2 ^ w - 1)) bound = true
          · exact Nat.le_trans hstep_ip (of_decide_eq_true hprune)
          · simp only [hprune, Bool.false_eq_true, ite_false] at hx
            rw [hconv_eq] at hx
            rw [ip_congr_left (D₂ := convNest (conv Q P :: Ps')) (fun c _ => by
              simp only [convNest]; exact getD_conv_assoc Q P (convNest Ps') c)]
            have hmemTail' : Forall2 (fun s' P' => enc (2 ^ w) P' ∈ bankOf s') tail.tail Ps'.tail := by
              cases hmemTail with
              | nil => cases hrest
              | cons _ hmt => exact hmt
            exact bnbFast_sound_go hw hrest hQP_len hQPM hlenPs' hmemTail' hsel' hx

/-- **Top-level soundness of `bnbFast`** on a verified `EnvDAGChain`. -/
theorem bnbFast_sound {w L bound M0 : Nat} {W : List Nat}
    {degOf tauOf : Nat → Nat} {bankOf : Nat → List Nat} {sizes : List Nat}
    {lvls : List (Bool × Nat × List Nat × Nat)} (hw : 1 ≤ w)
    (hWlen : W.length = L + 1) (hWlt : ∀ x ∈ W, x < 2 ^ w)
    (hchain : EnvDAGChain w L (RstarOf (2 ^ w) W) degOf tauOf bankOf sizes 0 M0 lvls)
    (hM0lt : M0 < 2 ^ w)
    (hbnb : bnbFast (2 ^ w - 1) bound lvls 0 1 = true)
    {Ps : List (List Nat)}
    (hlenPs : Forall2 (fun s P => P.length = degOf s + 1 ∧ P.sum = tauOf s) sizes Ps)
    (hmemTail : Forall2 (fun s P => enc (2 ^ w) P ∈ bankOf s) sizes.tail Ps.tail)
    (hsel : SelK lvls 0 (Ps.map (enc (2 ^ w)))) :
    ip (L + 1) (convNest Ps) W ≤ bound := by
  have hQ1 : (1 : Nat) = enc (2 ^ w) [1] := by simp [enc]
  rw [hQ1] at hbnb
  have hip := bnbFast_sound_go hw hchain (by simp) (by simpa using hM0lt) hlenPs hmemTail hsel hbnb
  have hvecW : vecOfR w (L + 1) (RstarOf (2 ^ w) W) = W := by
    rw [← hWlen]
    exact vecOfR_RstarOf hw W hWlt
  rw [hvecW] at hip
  rw [ip_congr_left (D₂ := convNest ([1] :: Ps)) (fun c _ => by
    simp only [convNest]; exact (getD_conv_one_left (convNest Ps) c).symm)]
  exact hip

/-! ## Permuting & sorting equal-size blocks into `SelK` order -/

/-- Build `isNew` flags for a list of sizes (with index `0` always `true`, and `i ≥ 2` `false`
when `sizes[i] = sizes[i-1]`). -/
def isNewFlagsGo : Bool → Nat → List Nat → List Bool
  | _, _, [] => []
  | true, _, s :: rest => true :: isNewFlagsGo false s rest
  | false, prev, s :: rest => decide (s ≠ prev) :: isNewFlagsGo false s rest

/-- For a shape order `head :: tail`, the `isNew` flags are `[true]` followed by equal-run flags on `tail`. -/
def isNewFlags : List Nat → List Bool
  | [] => []
  | _ :: tail => true :: isNewFlagsGo true 0 tail

/-- Sort a list of `(size, dist)` pairs in nondecreasing order of `enc (2^w) dist` within each
contiguous equal-size run of `tail`, preserving `convNest`! -/
theorem exists_sorted_run {α : Type} (key : α → Nat) :
    ∀ (l : List α), ∃ l' : List α, l.Perm l' ∧ l'.Pairwise (fun a b => key a ≤ key b)
  | [] => ⟨[], List.Perm.nil, List.Pairwise.nil⟩
  | a :: xs => by
    obtain ⟨ys, hp, hpw⟩ := exists_sorted_run key xs
    -- insert `a` into sorted `ys`
    have hins : ∀ (z : α) (zs : List α), zs.Pairwise (fun u v => key u ≤ key v) →
        ∃ zs', (z :: zs).Perm zs' ∧ zs'.Pairwise (fun u v => key u ≤ key v) := by
      intro z zs
      induction zs with
      | nil => intro _; exact ⟨[z], List.Perm.refl _, List.pairwise_singleton _ _⟩
      | cons b bs ih =>
        intro hpw'
        by_cases hle : key z ≤ key b
        · refine ⟨z :: b :: bs, List.Perm.refl _, List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hle
          · exact Nat.le_trans hle ((List.pairwise_cons.mp hpw').1 c hc')
        · obtain ⟨bs', hpb, hpwb⟩ := ih (List.pairwise_cons.mp hpw').2
          refine ⟨b :: bs', List.Perm.trans (List.Perm.swap b z bs) (List.Perm.cons b hpb),
            List.pairwise_cons.mpr ⟨?_, hpwb⟩⟩
          intro c hc
          have hc' := hpb.symm.subset hc
          rcases List.mem_cons.mp hc' with rfl | hc''
          · omega
          · exact (List.pairwise_cons.mp hpw').1 c hc''
    obtain ⟨zs, hpz, hpwz⟩ := hins a ys hpw
    exact ⟨zs, List.Perm.trans (List.Perm.cons a hp) hpz, hpwz⟩

theorem getD_conv_comm (A B : List Nat) (k : Nat) :
    (conv A B).getD k 0 = (conv B A).getD k 0 := by
  let base := max 2 (A.sum * B.sum + 2)
  have hB2 : 2 ≤ base := Nat.le_max_left _ _
  have h1 : ∀ d ∈ conv A B, d < base := fun d hd => by
    have hle := le_sum_of_mem hd
    rw [sum_conv] at hle
    exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _))
  have h2 : ∀ d ∈ conv B A, d < base := fun d hd => by
    have hle := le_sum_of_mem hd
    rw [sum_conv, Nat.mul_comm] at hle
    exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _))
  rw [← getD_enc hB2 (conv A B) h1 k, ← getD_enc hB2 (conv B A) h2 k,
    enc_conv, enc_conv, Nat.mul_comm]

theorem convNest_perm : ∀ {As Bs : List (List Nat)}, As.Perm Bs →
    ∀ c, (convNest As).getD c 0 = (convNest Bs).getD c 0
  | _, _, List.Perm.nil, _ => rfl
  | _, _, List.Perm.cons A h, c => by
    simp only [convNest]
    rw [getD_conv_sum, getD_conv_sum]
    apply sumTo_congr
    intro k _
    congr 1
    by_cases hk : k ≤ c
    · simp only [getDSub, hk, ite_true, convNest_perm h]
    · simp [getDSub, hk]
  | _, _, List.Perm.swap A B L, c => by
    simp only [convNest]
    rw [getD_conv_assoc B A (convNest L) c, getD_conv_assoc A B (convNest L) c]
    rw [getD_conv_comm (conv B A), getD_conv_comm (conv A B)]
    rw [getD_conv_sum, getD_conv_sum]
    apply sumTo_congr
    intro k _
    by_cases hk : k ≤ c
    · simp only [getDSub, hk, ite_true, getD_conv_comm B A]
    · simp [getDSub, hk]
  | _, _, List.Perm.trans h1 h2, c => (convNest_perm h1 c).trans (convNest_perm h2 c)

/-- Extract a block index achieving size `s` from a list of `(size, dist)` pairs. -/
theorem forall2_of_perm_match {α : Type} {f : α → Nat} :
    ∀ {xs : List Nat} {ys : List α}, xs.Perm (ys.map f) →
    ∃ ys' : List α, ys.Perm ys' ∧ ys'.map f = xs
  | [], ys, hp => by
    have : ys.map f = [] := hp.nil_eq.symm
    have hy : ys = [] := List.map_eq_nil_iff.mp this
    exact ⟨[], by rw [hy], rfl⟩
  | x :: xs, ys, hp => by
    have hx : x ∈ ys.map f := hp.subset List.mem_cons_self
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hy
    have hp' : xs.Perm ((l1 ++ l2).map f) := by
      have h1 : (f y :: xs).Perm (f y :: (l1 ++ l2).map f) := by
        refine hp.trans ?_
        simp only [List.map_append, List.map_cons]
        exact List.perm_middle
      exact (List.perm_cons (f y)).mp h1
    obtain ⟨rest, hprest, hmap⟩ := forall2_of_perm_match hp'
    refine ⟨y :: rest, ?_, by simp [hmap]⟩
    exact List.Perm.trans List.perm_middle (List.Perm.cons y hprest)

/-- Expand a list of `(size, count)` groups into flat sizes. -/
def expandGroups : List (Nat × Nat) → List Nat
  | [] => []
  | (s, c) :: gs => List.replicate c s ++ expandGroups gs

/-- Expand a list of `(size, count)` groups into `(isNew, size)` pairs (starting each group with `true`). -/
def groupNewFlags : List (Nat × Nat) → List (Bool × Nat)
  | [] => []
  | (_, 0) :: gs => groupNewFlags gs
  | (s, c + 1) :: gs => (true, s) :: List.replicate c (false, s) ++ groupNewFlags gs

theorem selK_of_sorted_run {w : Nat} {bnk : List Nat} :
    ∀ {c : Nat} {lvls : List (Bool × Nat × List Nat × Nat)} {prev : Nat} {Ps : List (List Nat)},
      lvls.map (fun l => (l.1, l.2.2.1)) = List.replicate c (false, bnk) →
      Ps.length = c →
      (∀ P ∈ Ps, enc (2 ^ w) P ∈ bnk) →
      (∀ P ∈ Ps, prev ≤ enc (2 ^ w) P) →
      Ps.Pairwise (fun a b => enc (2 ^ w) a ≤ enc (2 ^ w) b) →
      SelK lvls prev (Ps.map (enc (2 ^ w)))
  | 0, [], _, [], _, _, _, _, _ => trivial
  | 0, _ :: _, _, _, h, _, _, _, _ => by simp at h
  | 0, [], _, _ :: _, _, hlen, _, _, _ => by simp at hlen
  | c + 1, [], _, _, h, _, _, _, _ => by simp [List.replicate_succ] at h
  | c + 1, l :: lvls, prev, [], h, hlen, _, _, _ => by simp at hlen
  | c + 1, (isNew, sh, bnk', Rn) :: lvls, prev, P :: Ps, h, hlen, hmem, hprev, hpw => by
    simp only [List.map_cons, List.replicate_succ, List.cons.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, hrest⟩
    simp only [List.map_cons, SelK, Bool.false_eq_true, ite_false]
    refine ⟨hmem P List.mem_cons_self, hprev P List.mem_cons_self, ?_⟩
    exact selK_of_sorted_run hrest (by simpa using hlen)
      (fun Q hQ => hmem Q (List.mem_cons_of_mem _ hQ))
      (fun Q hQ => (List.pairwise_cons.mp hpw).1 Q hQ)
      (List.pairwise_cons.mp hpw).2

theorem forall2_append_elim {α β : Type} {R : α → β → Prop} :
    ∀ {xs₁ xs₂ : List α} {ys : List β}, Forall2 R (xs₁ ++ xs₂) ys →
      ∃ ys₁ ys₂, ys = ys₁ ++ ys₂ ∧ Forall2 R xs₁ ys₁ ∧ Forall2 R xs₂ ys₂
  | [], xs₂, ys, h => ⟨[], ys, rfl, Forall2.nil, h⟩
  | x :: xs₁, xs₂, [], h => by cases h
  | x :: xs₁, xs₂, y :: ys, Forall2.cons hxy hrest => by
    obtain ⟨ys₁, ys₂, rfl, h1, h2⟩ := forall2_append_elim hrest
    exact ⟨y :: ys₁, ys₂, rfl, Forall2.cons hxy h1, h2⟩

theorem forall2_replicate_perm {α : Type} {s : Nat} {R : Nat → α → Prop} :
    ∀ {c : Nat} {ys ys' : List α},
      Forall2 R (List.replicate c s) ys → ys.Perm ys' →
      Forall2 R (List.replicate c s) ys' := by
  intro c ys ys' h hperm
  have hlen : ys'.length = c := by
    rw [← hperm.length_eq, ← forall2_length_eq h, List.length_replicate]
  have hall : ∀ y ∈ ys', R s y := by
    intro y hy
    have hy' := hperm.symm.subset hy
    have : ∀ {xs : List Nat} {zs : List α}, Forall2 R xs zs →
        (∀ x ∈ xs, x = s) → ∀ z ∈ zs, R s z := by
      intro xs zs hf
      induction hf with
      | nil => intro _ _ hz; cases hz
      | cons hr _ ih =>
        intro hxs z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · rwa [← hxs _ List.mem_cons_self]
        · exact ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) z hz'
    exact this h (fun x hx => List.eq_of_mem_replicate hx) y hy'
  clear h hperm
  induction ys' generalizing c with
  | nil => cases hlen; exact Forall2.nil
  | cons y zs ih =>
    cases c with
    | zero => simp at hlen
    | succ c =>
      rw [List.replicate_succ]
      exact Forall2.cons (hall y List.mem_cons_self)
        (ih (by simpa using hlen) (fun z hz => hall z (List.mem_cons_of_mem _ hz)))

theorem selK_append :
    ∀ {lvls₁ lvls₂ : List (Bool × Nat × List Nat × Nat)} {prev : Nat} {xs₁ xs₂ : List Nat},
      (lvls₂ = [] ∨ ∃ sh bnk Rn rest, lvls₂ = (true, sh, bnk, Rn) :: rest) →
      lvls₁.length = xs₁.length →
      SelK lvls₁ prev xs₁ →
      SelK lvls₂ 0 xs₂ →
      SelK (lvls₁ ++ lvls₂) prev (xs₁ ++ xs₂)
  | [], lvls₂, prev, [], xs₂, hstart, _, _, hs2 => by
    rcases hstart with rfl | ⟨_, _, _, _, rfl⟩
    · cases xs₂ with | nil => trivial | cons _ _ => cases hs2
    · cases xs₂ with
      | nil => cases hs2
      | cons x xs =>
        simp only [List.nil_append, SelK, ite_true] at hs2 ⊢
        exact hs2
  | [], _, _, _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, _, _, [], _, _, hlen, _, _ => by simp at hlen
  | (isNew, sh, bnk, Rn) :: l1, lvls₂, prev, x :: xs₁, xs₂, hstart, hlen, hs1, hs2 => by
    simp only [List.cons_append, SelK] at hs1 ⊢
    exact ⟨hs1.1, hs1.2.1, selK_append hstart (by simpa using hlen) hs1.2.2 hs2⟩

theorem forall2_append {α β : Type} {R : α → β → Prop} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : Forall2 R xs₁ ys₁) (h2 : Forall2 R xs₂ ys₂) :
    Forall2 R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact Forall2.cons hr ih

/-- Given grouped tail sizes `gs` and distributions `Ps` matching `expandGroups gs`, sort within
each equal-size group to satisfy `SelK` while preserving all `Forall2` properties and `Perm`! -/
theorem exists_perm_selK_groups {w : Nat} {bankOf : Nat → List Nat} :
    ∀ (gs : List (Nat × Nat)) (lvls : List (Bool × Nat × List Nat × Nat))
      (Ps : List (List Nat)),
      lvls.map (fun l => (l.1, l.2.2.1)) =
        (groupNewFlags gs).map (fun p => (p.1, bankOf p.2)) →
      Forall2 (fun s P => enc (2 ^ w) P ∈ bankOf s) (expandGroups gs) Ps →
      ∃ Ps' : List (List Nat), Ps.Perm Ps' ∧
        (∀ R : Nat → List Nat → Prop,
          Forall2 R (expandGroups gs) Ps → Forall2 R (expandGroups gs) Ps') ∧
        SelK lvls 0 (Ps'.map (enc (2 ^ w)))
  | [], [], [], _, _ => ⟨[], List.Perm.nil, fun _ h => h, trivial⟩
  | [], _ :: _, _, h, _ => by simp [groupNewFlags] at h
  | [], [], _ :: _, _, h => by cases h
  | (s, 0) :: gs, lvls, Ps, hlvls, hmem => by
    simp only [expandGroups, List.replicate_zero, List.nil_append, groupNewFlags] at hlvls hmem ⊢
    exact exists_perm_selK_groups gs lvls Ps hlvls hmem
  | (s, c + 1) :: gs, lvls, Ps, hlvls, hmem => by
    simp only [expandGroups] at hmem ⊢
    obtain ⟨Ps₁, Ps₂, rfl, hmem1, hmem2⟩ := forall2_append_elim hmem
    have hlen1 : Ps₁.length = c + 1 := by rw [← forall2_length_eq hmem1, List.length_replicate]
    have hmap_len : lvls.length = (c + 1) + (groupNewFlags gs).length := by
      have := congrArg List.length hlvls
      simp only [List.length_map, groupNewFlags, List.length_cons, List.length_append,
        List.length_replicate] at this
      omega
    let lvls₁ := lvls.take (c + 1)
    let lvls₂ := lvls.drop (c + 1)
    have hlvls_eq : lvls = lvls₁ ++ lvls₂ := (List.take_append_drop (c + 1) lvls).symm
    have hlvls_map : lvls₁.map (fun l => (l.1, l.2.2.1)) ++ lvls₂.map (fun l => (l.1, l.2.2.1)) =
        ((true, bankOf s) :: List.replicate c (false, bankOf s)) ++
          (groupNewFlags gs).map (fun p => (p.1, bankOf p.2)) := by
      rw [← List.map_append, ← hlvls_eq, hlvls]
      simp [groupNewFlags, List.map_append, List.map_replicate]
    have hlen_l1 : lvls₁.length = c + 1 := by simp [lvls₁]; omega
    have hsplit_eq : ∀ {α : Type} {a b c d : List α}, a ++ b = c ++ d → a.length = c.length →
        a = c ∧ b = d := by
      intro α a b c d hab hlen
      have h1 : (a ++ b).take a.length = (c ++ d).take c.length := by rw [hab, hlen]
      have h2 : (a ++ b).drop a.length = (c ++ d).drop c.length := by rw [hab, hlen]
      simpa using And.intro h1 h2
    obtain ⟨hl1_map, hl2_map⟩ := hsplit_eq hlvls_map (by simp [hlen_l1])
    obtain ⟨Ps₂', hp2, hR2, hsel2⟩ := exists_perm_selK_groups gs lvls₂ Ps₂ hl2_map hmem2
    obtain ⟨Ps₁', hp1, hpw1⟩ := exists_sorted_run (enc (2 ^ w)) Ps₁
    have hlen1' : Ps₁'.length = c + 1 := by rw [← hp1.length_eq, hlen1]
    have hmem1' : Forall2 (fun s' P => enc (2 ^ w) P ∈ bankOf s') (List.replicate (c + 1) s) Ps₁' :=
      forall2_replicate_perm hmem1 hp1
    have hall1' : ∀ P ∈ Ps₁', enc (2 ^ w) P ∈ bankOf s := by
      intro P hP
      have : ∀ {xs : List Nat} {zs : List (List Nat)},
          Forall2 (fun s' Q => enc (2 ^ w) Q ∈ bankOf s') xs zs →
          (∀ x ∈ xs, x = s) → ∀ z ∈ zs, enc (2 ^ w) z ∈ bankOf s := by
        intro xs zs hf
        induction hf with
        | nil => intro _ _ hz; cases hz
        | cons hr _ ih =>
          intro hxs z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · rwa [← hxs _ List.mem_cons_self]
          · exact ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) z hz'
      exact this hmem1' (fun x hx => List.eq_of_mem_replicate hx) P hP
    have hsel1 : SelK lvls₁ 0 (Ps₁'.map (enc (2 ^ w))) := by
      cases hl1 : lvls₁ with
      | nil => simp [hl1] at hlen_l1
      | cons l0 ltail =>
        cases hP1 : Ps₁' with
        | nil => simp [hP1] at hlen1'
        | cons P0 Ptail =>
          rw [hl1] at hl1_map
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hl1_map
          rcases l0 with ⟨isNew0, sh0, bnk0, Rn0⟩
          rcases hl1_map with ⟨⟨rfl, rfl⟩, hltail_map⟩
          simp only [List.map_cons, SelK, ite_true]
          refine ⟨hall1' P0 (hP1 ▸ List.mem_cons_self), Nat.zero_le _, ?_⟩
          rw [hP1] at hpw1
          exact selK_of_sorted_run hltail_map (by simp [hP1] at hlen1'; omega)
            (fun Q hQ => hall1' Q (hP1 ▸ List.mem_cons_of_mem _ hQ))
            (fun Q hQ => (List.pairwise_cons.mp hpw1).1 Q hQ)
            (List.pairwise_cons.mp hpw1).2
    have hstart2 : lvls₂ = [] ∨ ∃ sh bnk Rn rest, lvls₂ = (true, sh, bnk, Rn) :: rest := by
      cases hl2 : lvls₂ with
      | nil => exact Or.inl rfl
      | cons l0 rest =>
        rw [hl2] at hl2_map
        have hhead_true : ∀ gs' : List (Nat × Nat),
            groupNewFlags gs' = [] ∨ ∃ s' t', groupNewFlags gs' = (true, s') :: t' := by
          intro gs'
          induction gs' with
          | nil => exact Or.inl rfl
          | cons g rest' ih =>
            rcases g with ⟨s', c'⟩
            cases c' with
            | zero => simpa [groupNewFlags] using ih
            | succ c' => exact Or.inr ⟨s', _, rfl⟩
        rcases hhead_true gs with he | ⟨s', t', he⟩
        · simp [he] at hl2_map
        · rw [he] at hl2_map
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hl2_map
          rcases l0 with ⟨isNew0, sh0, bnk0, Rn0⟩
          rcases hl2_map.1 with ⟨rfl, _⟩
          exact Or.inr ⟨sh0, bnk0, Rn0, rest, rfl⟩
    refine ⟨Ps₁' ++ Ps₂', hp1.append hp2, fun R hR => ?_, ?_⟩
    · obtain ⟨A, B, hAB, hRA, hRB⟩ := forall2_append_elim hR
      have hlenA : A.length = Ps₁.length := by rw [← forall2_length_eq hRA, List.length_replicate, hlen1]
      obtain ⟨rfl, rfl⟩ := hsplit_eq hAB hlenA.symm
      exact forall2_append (forall2_replicate_perm hRA hp1) (hR2 R hRB)
    · rw [hlvls_eq, List.map_append]
      exact selK_append hstart2 (by simp [hlen_l1, hlen1']) hsel1 hsel2

/-! ## Clean universal `ShapeCertified` abstraction & bridges to `Statement k` -/

/-- A block shape `sh` is **certified for `k`** if for every coordinate-to-block labelling
`bs : List (Fin 9)` of length `3 * k + 1` with `shapeOf (fun b => bs.count b) = sh` and every
balanced histogram assignment `m`, there exist `2 * k - 3` per-window bad-word upper bounds
summing strictly below the product-set size `count (inS bs m) (words (3 * k + 1))`. -/
def ShapeCertified (k : Nat) (sh : List Nat) : Prop :=
  ∀ (bs : List (Fin 9)) (m : Fin 9 → ColorCounts),
    bs.length = 3 * k + 1 →
    shapeOf (fun b => bs.count b) = sh →
    (∀ b, m b ∈ balancedOf (bs.count b)) →
    ∃ bounds : List Nat, bounds.length = 2 * k - 3 ∧
      bounds.sum < count (inS bs m) (words (3 * k + 1)) ∧
      ∀ r, r < 2 * k - 3 → ∀ e : Word, e.length = 3 * k + 1 →
        count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) ≤ bounds.getD r 0

/-- Helper: nonzero block labels of `n : Fin 9 → Nat` have sizes permuting to `shapeOf n`. -/
theorem nonzero_blocks_perm_shapeOf (n : Fin 9 → Nat) :
    (((List.finRange 9).filter fun b => n b != 0).map n).Perm (shapeOf n) := by
  unfold shapeOf
  have h1 : ∀ (l : List (Fin 9)), l.Perm (l.foldr (insertBy n) []) := by
    intro l
    induction l with
    | nil => exact List.Perm.nil
    | cons x xs ih =>
      simp only [List.foldr_cons]
      have hins : ∀ (a : Fin 9) (ys : List (Fin 9)), (a :: ys).Perm (insertBy n a ys) := by
        intro a ys
        induction ys with
        | nil => exact List.Perm.refl _
        | cons y ys' ihy =>
          unfold insertBy
          split
          · exact List.Perm.refl _
          · exact List.Perm.trans (List.Perm.swap y a ys') (List.Perm.cons y ihy)
      exact List.Perm.trans (List.Perm.cons x ih) (hins x _)
  exact (h1 _).map n

/-- Helper: zero-count blocks contribute `[1]` (identity of `convNest`) to `jointColsK`! -/
theorem distJK_zero (stride : Nat) {m h : ColorCounts}
    (hm : m.1 + m.2.1 + m.2.2 = 0) (hh : h.1 + h.2.1 + h.2.2 = 0) :
    distJK stride m h = [1] := by
  rcases m with ⟨m1, m2, m3⟩
  rcases h with ⟨h1, h2, h3⟩
  dsimp only at hm hh
  have hm1 : m1 = 0 := by omega
  have hm2 : m2 = 0 := by omega
  have hm3 : m3 = 0 := by omega
  have hh1 : h1 = 0 := by omega
  have hh2 : h2 = 0 := by omega
  have hh3 : h3 = 0 := by omega
  subst hm1 hm2 hm3 hh1 hh2 hh3
  simp [distJK, numericTableProducts, numericHistogram, simplex, dot, jointEventK,
    TernaryMultinomial.multinomial, TernaryMultinomial.fact, TernaryMultinomial.denominator, bit]

theorem convNest_filter_nonzero {stride : Nat} (cs : List (Fin 9 × Digit))
    (m : Fin 9 → ColorCounts) (hm : ∀ b, m b ∈ balancedOf ((cs.map Prod.fst).count b)) :
    ∀ c, (jointColsK stride m cs).getD c 0 =
      (convNest (((List.finRange 9).filter fun b => (cs.map Prod.fst).count b != 0).map
        fun b => distJK stride (m b) (wordCounts (esub b cs)))).getD c 0 := by
  have hgen : ∀ (l : List (Fin 9)) (c : Nat),
      (convNest (l.map fun b => distJK stride (m b) (wordCounts (esub b cs)))).getD c 0 =
      (convNest ((l.filter fun b => (cs.map Prod.fst).count b != 0).map
        fun b => distJK stride (m b) (wordCounts (esub b cs)))).getD c 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro c
      by_cases h0 : (cs.map Prod.fst).count b = 0
      · have hb : ((cs.map Prod.fst).count b != 0) = false := by simp [h0]
        simp only [List.map_cons, List.filter_cons, hb, convNest]
        have hm0 : (m b).1 + (m b).2.1 + (m b).2.2 = 0 := by
          rw [total_of_mem_balancedOf (hm b), h0]
        have hh0 : (wordCounts (esub b cs)).1 + (wordCounts (esub b cs)).2.1 +
            (wordCounts (esub b cs)).2.2 = 0 := by
          rw [wordCounts_total, esub_length_count, h0]
        rw [distJK_zero stride hm0 hh0, getD_conv_one_left]
        exact ih c
      · have hb : ((cs.map Prod.fst).count b != 0) = true := by simp [h0]
        simp only [List.filter_cons, hb, ite_true, List.map_cons, convNest]
        rw [getD_conv_sum, getD_conv_sum]
        apply sumTo_congr
        intro k _
        by_cases hk : k ≤ c
        · simp only [getDSub, hk, ite_true, ih (c - k)]
        · simp [getDSub, hk]
  exact hgen (List.finRange 9)

/-- Helper: zero-count blocks also contribute `[1]` to 1D `distCols`! -/
theorem distL_zero {m h : ColorCounts}
    (hm : m.1 + m.2.1 + m.2.2 = 0) (hh : h.1 + h.2.1 + h.2.2 = 0) :
    distL m h = [1] := by
  rcases m with ⟨m1, m2, m3⟩
  rcases h with ⟨h1, h2, h3⟩
  dsimp only at hm hh
  have hm1 : m1 = 0 := by omega
  have hm2 : m2 = 0 := by omega
  have hm3 : m3 = 0 := by omega
  have hh1 : h1 = 0 := by omega
  have hh2 : h2 = 0 := by omega
  have hh3 : h3 = 0 := by omega
  subst hm1 hm2 hm3 hh1 hh2 hh3
  decide

theorem distCols_filter_nonzero (cs : List (Fin 9 × Digit))
    (m : Fin 9 → ColorCounts) (hm : ∀ b, m b ∈ balancedOf ((cs.map Prod.fst).count b)) :
    ∀ c, (distCols m cs).getD c 0 =
      (convNest (((List.finRange 9).filter fun b => (cs.map Prod.fst).count b != 0).map
        fun b => distL (m b) (wordCounts (esub b cs)))).getD c 0 := by
  have hgen : ∀ (l : List (Fin 9)) (c : Nat),
      (convNest (l.map fun b => distL (m b) (wordCounts (esub b cs)))).getD c 0 =
      (convNest ((l.filter fun b => (cs.map Prod.fst).count b != 0).map
        fun b => distL (m b) (wordCounts (esub b cs)))).getD c 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro c
      by_cases h0 : (cs.map Prod.fst).count b = 0
      · have hb : ((cs.map Prod.fst).count b != 0) = false := by simp [h0]
        simp only [List.map_cons, List.filter_cons, hb, convNest]
        have hm0 : (m b).1 + (m b).2.1 + (m b).2.2 = 0 := by
          rw [total_of_mem_balancedOf (hm b), h0]
        have hh0 : (wordCounts (esub b cs)).1 + (wordCounts (esub b cs)).2.1 +
            (wordCounts (esub b cs)).2.2 = 0 := by
          rw [wordCounts_total, esub_length_count, h0]
        rw [distL_zero hm0 hh0, getD_conv_one_left]
        exact ih c
      · have hb : ((cs.map Prod.fst).count b != 0) = true := by simp [h0]
        simp only [List.filter_cons, hb, ite_true, List.map_cons, convNest]
        rw [getD_conv_sum, getD_conv_sum]
        apply sumTo_congr
        intro k _
        by_cases hk : k ≤ c
        · simp only [getDSub, hk, ite_true, ih (c - k)]
        · simp [getDSub, hk]
  exact hgen (List.finRange 9)

/-- Product-set size equals `(sh.map tauOf).prod` for any coordinate labelling `bs` of shape `sh`. -/
theorem count_inS_eq_shape_mass (bs : List (Fin 9)) (m : Fin 9 → ColorCounts)
    (hm : ∀ b, m b ∈ balancedOf (bs.count b)) :
    count (inS bs m) (words bs.length) = ((shapeOf fun b => bs.count b).map tauOf).prod := by
  let cs : List (Fin 9 × Digit) := bs.map fun b => (b, Digit.a)
  have hfst : cs.map Prod.fst = bs := by simp [cs, Function.comp_def]
  have hlen : cs.length = bs.length := by simp [cs]
  have h1 := count_inS_cols cs m
  rw [hfst, hlen] at h1
  rw [h1]
  unfold distCols
  rw [sum_convNest]
  have hmap : ((List.finRange 9).map fun b => distL (m b) (wordCounts (esub b cs))).map List.sum =
      (List.finRange 9).map fun b => tauOf (bs.count b) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply, distL_sum, wordCounts_total, esub_length_count, hfst]
    exact multinomial_of_mem_balancedOf (hm b)
  rw [hmap]
  have hfilt : ∀ l : List (Fin 9),
      (l.map fun b => tauOf (bs.count b)).prod =
      ((l.filter fun b => bs.count b != 0).map fun b => tauOf (bs.count b)).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons b l' ih =>
      by_cases h0 : bs.count b = 0
      · have htau0 : tauOf 0 = 1 := by decide
        simp [h0, htau0, ih]
      · simp [h0, ih]
  rw [hfilt (List.finRange 9)]
  have perm_prod_eq : ∀ {l1 l2 : List Nat}, l1.Perm l2 → l1.prod = l2.prod := by
    intro l1 l2 hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y l => simp [Nat.mul_left_comm]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hperm := nonzero_blocks_perm_shapeOf (fun b => bs.count b)
  have hpm := perm_prod_eq (hperm.map tauOf)
  rw [List.map_map] at hpm
  exact hpm

theorem map_fst_zip_eq {α β : Type} : ∀ {l1 : List α} {l2 : List β},
    l1.length = l2.length → (List.zip l1 l2).map Prod.fst = l1
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: as, b :: bs, h => by
    show a :: (List.zip as bs).map Prod.fst = a :: as
    rw [map_fst_zip_eq (by simpa using h)]

theorem map_snd_zip_eq {α β : Type} : ∀ {l1 : List α} {l2 : List β},
    l1.length = l2.length → (List.zip l1 l2).map Prod.snd = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: as, b :: bs, h => by
    show b :: (List.zip as bs).map Prod.snd = b :: bs
    rw [map_snd_zip_eq (by simpa using h)]

/-- **1D union bound on `badWord`** (`≤ 3 * bound` when each colour shift has 1D `winVal ≤ bound`). -/
theorem count_badWord_le_three_mul_1D (k r : Nat) (bs : List (Fin 9))
    (m : Fin 9 → ColorCounts) (e : Word) (hbs : bs.length = 3 * k + 1) (he : e.length = 3 * k + 1)
    (bound : Nat)
    (h1d : ∀ d : Digit,
      winVal (k + 1 - (r + 4)) (k + (r + 4) + 1) (distCols m (List.zip bs (shiftWord d e))) ≤ bound) :
    count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) ≤ 3 * bound := by
  have hzip_fst : ∀ d : Digit, (List.zip bs (shiftWord d e)).map Prod.fst = bs := fun d =>
    map_fst_zip_eq (by rw [hbs, shiftWord_length, he])
  have hzip_snd : ∀ d : Digit, (List.zip bs (shiftWord d e)).map Prod.snd = shiftWord d e := fun d =>
    map_snd_zip_eq (by rw [hbs, shiftWord_length, he])
  have hzip_len : ∀ d : Digit, (List.zip bs (shiftWord d e)).length = 3 * k + 1 := fun d => by
    rw [List.length_zip, hbs, shiftWord_length, he, Nat.min_self]
  have hcb : ∀ d : Digit,
      count (fun w => inS bs m w && !goodColor k (r + 4) (agreeW (shiftWord d e) w)) (words (3 * k + 1)) ≤ bound := by
    intro d
    have h := count_bad_cols k (r + 4) (List.zip bs (shiftWord d e)) m
    rw [hzip_fst d, hzip_snd d, hzip_len d] at h
    rw [h]
    exact h1d d
  have hbad_le : count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) ≤
      count (fun w => inS bs m w && !goodColor k (r + 4) (agreeW (shiftWord .a e) w)) (words (3 * k + 1)) +
      count (fun w => inS bs m w && !goodColor k (r + 4) (agreeW (shiftWord .b e) w)) (words (3 * k + 1)) +
      count (fun w => inS bs m w && !goodColor k (r + 4) (agreeW (shiftWord .c e) w)) (words (3 * k + 1)) := by
    have hstep : ∀ l : List Word, (∀ w ∈ l, w.length = 3 * k + 1) →
        count (fun w => inS bs m w && badWord k (r + 4) e w) l ≤
        count (fun w => inS bs m w && !goodColor k (r + 4) (agreeW (shiftWord .a e) w)) l +
        count (fun w => inS bs m w && !goodColor k (r + 4) (agreeW (shiftWord .b e) w)) l +
        count (fun w => inS bs m w && !goodColor k (r + 4) (agreeW (shiftWord .c e) w)) l := by
      intro l hl
      induction l with
      | nil => simp [count]
      | cons w ws ih =>
        have hw : w.length = 3 * k + 1 := hl w List.mem_cons_self
        have hew : e.length = w.length := he.trans hw.symm
        have ih' := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
        simp only [count]
        have hpt : bit (inS bs m w && badWord k (r + 4) e w) ≤
            bit (inS bs m w && !goodColor k (r + 4) (agreeW (shiftWord .a e) w)) +
            bit (inS bs m w && !goodColor k (r + 4) (agreeW (shiftWord .b e) w)) +
            bit (inS bs m w && !goodColor k (r + 4) (agreeW (shiftWord .c e) w)) := by
          unfold badWord good wordCounts
          rw [tally_differenceWord .a e w hew, tally_differenceWord .b e w hew,
            tally_differenceWord .c e w hew]
          cases inS bs m w <;>
            cases goodColor k (r + 4) (agreeW (shiftWord .a e) w) <;>
            cases goodColor k (r + 4) (agreeW (shiftWord .b e) w) <;>
            cases goodColor k (r + 4) (agreeW (shiftWord .c e) w) <;> decide
        omega
    exact hstep (words (3 * k + 1)) (fun w hw => (mem_words_iff_length w _).mp hw)
  have ha := hcb .a
  have hb := hcb .b
  have hc := hcb .c
  omega

/-- **Single 1D window bound via `EnvSuffixOK` + `rootBoundOK`** (zero branching, shared DAG!). -/
theorem win1D_bound_of_dag {k w1d r head Mtail R1 bound : Nat}
    {bank1D : Nat → List Nat} {tail : List Nat}
    (hw : 1 ≤ w1d)
    (hbanks : ∀ s ∈ head :: tail, Bank1DFactsK w1d bank1D s)
    (htail : EnvSuffixOK w1d (3 * k + 1) (RstarOf (2 ^ w1d) (win1DKernel k r)) id tauOf bank1D tail head Mtail R1)
    (hMpos : 1 ≤ Mtail) (hMlt : tauOf head * Mtail < 2 ^ w1d)
    (hroot : rootBoundOK w1d head bound R1 (bank1D head) = true)
    (bs : List (Fin 9)) (m : Fin 9 → ColorCounts) (e : Word)
    (hbs : bs.length = 3 * k + 1) (he : e.length = 3 * k + 1)
    (hperm : (head :: tail).Perm (shapeOf fun b => bs.count b))
    (hm : ∀ b, m b ∈ balancedOf (bs.count b)) :
    count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) ≤ 3 * bound := by
  refine count_badWord_le_three_mul_1D k r bs m e hbs he bound fun d => ?_
  let cs := List.zip bs (shiftWord d e)
  have hfst : cs.map Prod.fst = bs := map_fst_zip_eq (by rw [hbs, shiftWord_length, he])
  have hlen : cs.length = 3 * k + 1 := by rw [List.length_zip, hbs, shiftWord_length, he, Nat.min_self]
  have hWlt : ∀ x ∈ win1DKernel k r, x < 2 ^ w1d := by
    intro x hx
    unfold win1DKernel win1DVec at hx
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    have h2 : 2 ≤ 2 ^ w1d := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ w1d := Nat.pow_le_pow_right (by decide) hw
    split <;> omega
  have hvec : vecOfR w1d (3 * k + 1 + 1) (RstarOf (2 ^ w1d) (win1DKernel k r)) = win1DKernel k r := by
    have hwl : (win1DKernel k r).length = 3 * k + 1 + 1 := by simp [win1DKernel, win1DVec]
    rw [← hwl]
    exact vecOfR_RstarOf hw _ hWlt
  have hlenD : (distCols m cs).length ≤ 3 * k + 1 + 1 := by
    have hnil : ∀ D ∈ (List.finRange 9).map
        (fun t => distL (m t) (wordCounts (esub t cs))), D ≠ [] := by
      intro D hD
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hD
      simp [distL]
    unfold distCols
    rw [convNest_length _ hnil, List.map_map]
    rw [show (fun D : List Nat => D.length - 1) ∘
        (fun t : Fin 9 => distL (m t) (wordCounts (esub t cs))) =
        (fun t => (esub t cs).length) by
      funext t; simp [distL_length, wordCounts_total]]
    rw [sum9_eq_map, sum9_esub_length cs, hlen]
    exact Nat.le_refl _
  rw [winVal_eq_ip hlenD (by omega)]
  change ip (3 * k + 1 + 1) (distCols m cs) (win1DKernel k r) ≤ bound
  let nz := (List.finRange 9).filter fun b => bs.count b != 0
  have hnz_perm : (head :: tail).Perm (nz.map fun b => bs.count b) :=
    hperm.trans (nonzero_blocks_perm_shapeOf (fun b => bs.count b)).symm
  obtain ⟨bs', hbs'_perm, hbs'_map⟩ := forall2_of_perm_match hnz_perm
  cases bs' with
  | nil => simp at hbs'_map
  | cons b0 btail =>
    simp only [List.map_cons, List.cons.injEq] at hbs'_map
    rcases hbs'_map with ⟨hb0, hbtail⟩
    let mkD : Fin 9 → List Nat := fun b => distL (m b) (wordCounts (esub b cs))
    have hcs_eq : ∀ c, (distCols m cs).getD c 0 = (convNest ((b0 :: btail).map mkD)).getD c 0 := by
      intro c
      rw [distCols_filter_nonzero cs m (by simpa [hfst] using hm) c]
      simp only [hfst]
      exact convNest_perm (hbs'_perm.map mkD) c
    rw [ip_congr_left (fun c _ => hcs_eq c), ← hvec]
    simp only [List.map_cons]
    have hblock : ∀ b : Fin 9, bs.count b ∈ head :: tail →
        enc (2 ^ w1d) (mkD b) ∈ bank1D (bs.count b) ∧
        (mkD b).length = bs.count b + 1 ∧ (mkD b).sum = tauOf (bs.count b) := by
      intro b hmem
      have hsub_len : (esub b cs).length = bs.count b := by rw [esub_length_count, hfst]
      have hwc : wordCounts (esub b cs) ∈ simplex (bs.count b) := by
        rcases h : wordCounts (esub b cs) with ⟨x, y, z⟩
        rw [mem_simplex]
        have ht := wordCounts_total (esub b cs)
        rw [h] at ht
        simpa [hsub_len] using ht
      have hlen' : (mkD b).length = bs.count b + 1 := by
        simp [mkD, distL_length, wordCounts_total, hsub_len]
      have hsum' : (mkD b).sum = tauOf (bs.count b) := by
        simp only [mkD, distL_sum, wordCounts_total, hsub_len]
        exact multinomial_of_mem_balancedOf (hm b)
      exact ⟨(hbanks _ hmem).mem (m b) (hm b) (wordCounts (esub b cs)) hwc, hlen', hsum'⟩
    have hP0 : enc (2 ^ w1d) (mkD b0) ∈ bank1D head ∧
        (mkD b0).length = head + 1 ∧ (mkD b0).sum = tauOf head := by
      have h := hblock b0 (hb0 ▸ List.mem_cons_self)
      rwa [hb0] at h
    have hPs : Forall2 (fun s P => enc (2 ^ w1d) P ∈ bank1D s ∧ P.length = s + 1 ∧ P.sum = tauOf s)
        tail (btail.map mkD) := by
      have hgen : ∀ (bs_l : List (Fin 9)) (sz_l : List Nat),
          bs_l.map (fun b => bs.count b) = sz_l →
          (∀ s ∈ sz_l, s ∈ head :: tail) →
          Forall2 (fun s P => enc (2 ^ w1d) P ∈ bank1D s ∧ P.length = s + 1 ∧ P.sum = tauOf s)
            sz_l (bs_l.map mkD) := by
        intro bs_l
        induction bs_l with
        | nil => intro sz_l h _; cases h; exact Forall2.nil
        | cons x xs ih =>
          intro sz_l h hall
          cases sz_l with
          | nil => simp at h
          | cons s ss =>
            simp only [List.map_cons, List.cons.injEq] at h
            rcases h with ⟨hxs, hss⟩
            rw [List.map_cons]
            refine Forall2.cons ?_ (ih ss hss fun t ht => hall t (List.mem_cons_of_mem _ ht))
            have hb := hblock x (hxs ▸ hall s List.mem_cons_self)
            rwa [hxs] at hb
      exact hgen btail tail hbtail (fun s hs => List.mem_cons_of_mem _ hs)
    exact rootBoundOK_sound hw htail hMpos hMlt hroot hP0 hPs

/-- **Single 2D window bound via `EnvSuffixOK` + `S₃` `rootBoundOK`** (zero branching!). -/
theorem win2D_bound_of_dag0 {k stride w2d r head Mtail R1 bound : Nat}
    {bankS3 bank2D : Nat → List Nat} {tail : List Nat}
    (hstr : 3 * k + 1 < stride) (hw : 1 ≤ w2d)
    (hbanks : ∀ s ∈ head :: tail, JointBankFactsK stride w2d bankS3 bank2D s)
    (htail : EnvSuffixOK w2d (stride * (3 * k + 1)) (win2DKernel k stride w2d r)
      (fun s => stride * s) tauOf bank2D tail (stride * head) Mtail R1)
    (hMpos : 1 ≤ Mtail) (hMlt : tauOf head * Mtail < 2 ^ w2d)
    (hroot : rootBoundOK w2d (stride * head) bound R1 (bankS3 head) = true)
    (bs : List (Fin 9)) (m : Fin 9 → ColorCounts) (e : Word)
    (hbs : bs.length = 3 * k + 1) (he : e.length = 3 * k + 1)
    (hperm : (head :: tail).Perm (shapeOf fun b => bs.count b))
    (hm : ∀ b, m b ∈ balancedOf (bs.count b)) :
    count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) ≤ bound := by
  have hs1 : 1 ≤ stride := by omega
  let nz := (List.finRange 9).filter fun b => bs.count b != 0
  have hnz_perm : (head :: tail).Perm (nz.map fun b => bs.count b) :=
    hperm.trans (nonzero_blocks_perm_shapeOf (fun b => bs.count b)).symm
  obtain ⟨bs', hbs'_perm, hbs'_map⟩ := forall2_of_perm_match hnz_perm
  cases bs' with
  | nil => simp at hbs'_map
  | cons b0 btail =>
    simp only [List.map_cons, List.cons.injEq] at hbs'_map
    rcases hbs'_map with ⟨hb0, hbtail⟩
    -- Apply `S₃` symmetry to choose `(sgn, δ)` putting block `b0` into `bankS3 head`!
    let cs0 := List.zip bs e
    have hcs0_fst : cs0.map Prod.fst = bs := map_fst_zip_eq (by rw [hbs, he])
    have hwc0 : wordCounts (esub b0 cs0) ∈ simplex head := by
      rcases h : wordCounts (esub b0 cs0) with ⟨x, y, z⟩
      rw [mem_simplex]
      have ht := wordCounts_total (esub b0 cs0)
      rw [h, esub_length_count, hcs0_fst, hb0] at ht
      exact ht
    have hm0 : m b0 ∈ balancedOf head := hb0 ▸ hm b0
    obtain ⟨sgn, δ, hs3mem⟩ := (hbanks head List.mem_cons_self).s3 (m b0) hm0 _ hwc0
    -- Define `m'` and `e'` transformed by `(sgn, δ)`
    let m' : Fin 9 → ColorCounts := fun b => if sgn then negCounts (m b) else m b
    let e' : Word := shiftWord δ (if sgn then negWord e else e)
    have he'_len : e'.length = 3 * k + 1 := by
      simp only [e', shiftWord_length]
      cases sgn <;> simp [negWord_length, he]
    have hm' : ∀ b, m' b ∈ balancedOf (bs.count b) := fun b => by
      simp only [m']
      cases sgn
      · exact hm b
      · exact negCounts_mem_balancedOf (hm b)
    have hcnt_eq : count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) =
        count (fun w => inS bs m' w && badWord k (r + 4) e' w) (words (3 * k + 1)) := by
      simp only [m', e']
      cases sgn
      · simp only [Bool.false_eq_true, ite_false]
        apply count_congr_mem; intro w _
        rw [badWord_shiftWord]
      · simp only [ite_true]
        rw [count_bad_negWord]
        apply count_congr_mem; intro w _
        rw [badWord_shiftWord]
    rw [hcnt_eq]
    let cs := List.zip bs e'
    have hfst : cs.map Prod.fst = bs := map_fst_zip_eq (by rw [hbs, he'_len])
    have hsnd : cs.map Prod.snd = e' := map_snd_zip_eq (by rw [hbs, he'_len])
    have hlen : cs.length = 3 * k + 1 := by rw [List.length_zip, hbs, he'_len, Nat.min_self]
    rw [← hfst, ← hsnd, count_total_bad_colsK k stride r hstr cs m' hlen]
    -- Show `wordCounts (esub b0 cs) = shiftCounts δ (if sgn then negCounts (wordCounts (esub b0 cs0)) else ...)`
    have hzip_map : ∀ (f : Digit → Digit) (l1 : List (Fin 9)) (l2 : Word),
        List.zip l1 (l2.map f) = (List.zip l1 l2).map (fun q => (q.1, f q.2)) := by
      intro f l1
      induction l1 with
      | nil => intro l2; cases l2 <;> rfl
      | cons a as ih =>
        intro l2
        cases l2 with
        | nil => rfl
        | cons x xs =>
          show (a, f x) :: List.zip as (xs.map f) = (a, f x) :: (List.zip as xs).map (fun q => (q.1, f q.2))
          rw [ih]
    have hwc_b0 : wordCounts (esub b0 cs) =
        shiftCounts δ (if sgn then negCounts (wordCounts (esub b0 cs0)) else wordCounts (esub b0 cs0)) := by
      simp only [cs, e', shiftWord]
      rw [hzip_map, esub_shift, wordCounts_shiftWord]
      congr 1
      cases sgn
      · rfl
      · simp only [ite_true, negWord]
        rw [hzip_map, esub_negWord, wordCounts_neg]
        rfl
    let mkD : Fin 9 → List Nat := fun b => distJK stride (m' b) (wordCounts (esub b cs))
    have hcs_eq : ∀ c, (jointColsK stride m' cs).getD c 0 = (convNest ((b0 :: btail).map mkD)).getD c 0 := by
      intro c
      rw [convNest_filter_nonzero cs m' (by simpa [hfst] using hm') c]
      simp only [hfst]
      exact convNest_perm (hbs'_perm.map mkD) c
    have hvec : vecOfR w2d (stride * (3 * k + 1) + 1) (win2DKernel k stride w2d r) = winWK k stride r := by
      unfold win2DKernel
      rw [← winWK_length k stride r]
      exact vecOfR_RstarOf hw _ (winWK_lt k stride r w2d hw)
    rw [ip_congr_left (fun c _ => hcs_eq c), ← hvec]
    simp only [List.map_cons]
    have hsub_len : ∀ b, (esub b cs).length = bs.count b := fun b => by rw [esub_length_count, hfst]
    have hP0 : enc (2 ^ w2d) (mkD b0) ∈ bankS3 head ∧
        (mkD b0).length = stride * head + 1 ∧ (mkD b0).sum = tauOf head := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [mkD, m', hwc_b0]
        exact hs3mem
      · simp [mkD, distJK_length, wordCounts_total, hsub_len, hb0]
      · simp only [mkD, distJK_sum hs1, wordCounts_total, hsub_len, hb0]
        exact multinomial_of_mem_balancedOf (hb0 ▸ hm' b0)
    have hblock : ∀ b : Fin 9, bs.count b ∈ head :: tail →
        enc (2 ^ w2d) (mkD b) ∈ bank2D (bs.count b) ∧
        (mkD b).length = stride * bs.count b + 1 ∧ (mkD b).sum = tauOf (bs.count b) := by
      intro b hmem
      have hwc : wordCounts (esub b cs) ∈ simplex (bs.count b) := by
        rcases h : wordCounts (esub b cs) with ⟨x, y, z⟩
        rw [mem_simplex]
        have ht := wordCounts_total (esub b cs)
        rw [h, hsub_len] at ht
        exact ht
      refine ⟨(hbanks _ hmem).mem (m' b) (hm' b) _ hwc, ?_, ?_⟩
      · simp [mkD, distJK_length, wordCounts_total, hsub_len]
      · simp only [mkD, distJK_sum hs1, wordCounts_total, hsub_len]
        exact multinomial_of_mem_balancedOf (hm' b)
    have hPs : Forall2
        (fun s P => enc (2 ^ w2d) P ∈ bank2D s ∧ P.length = stride * s + 1 ∧ P.sum = tauOf s)
        tail (btail.map mkD) := by
      have hgen : ∀ (bs_l : List (Fin 9)) (sz_l : List Nat),
          bs_l.map (fun b => bs.count b) = sz_l →
          (∀ s ∈ sz_l, s ∈ head :: tail) →
          Forall2 (fun s P => enc (2 ^ w2d) P ∈ bank2D s ∧ P.length = stride * s + 1 ∧ P.sum = tauOf s)
            sz_l (bs_l.map mkD) := by
        intro bs_l
        induction bs_l with
        | nil => intro sz_l h _; cases h; exact Forall2.nil
        | cons x xs ih =>
          intro sz_l h hall
          cases sz_l with
          | nil => simp at h
          | cons s ss =>
            simp only [List.map_cons, List.cons.injEq] at h
            rcases h with ⟨hxs, hss⟩
            rw [List.map_cons]
            refine Forall2.cons ?_ (ih ss hss fun t ht => hall t (List.mem_cons_of_mem _ ht))
            have hb := hblock x (hxs ▸ hall s List.mem_cons_self)
            rwa [hxs] at hb
      exact hgen btail tail hbtail (fun s hs => List.mem_cons_of_mem _ hs)
    exact rootBoundOK_sound hw htail hMpos hMlt hroot hP0 hPs

/-- **Single 2D window bound via `EnvDAGChain` + `S₃` + `bnbFast`** (branch-and-bound!). -/
theorem win2D_bound_of_bnb {k stride w2d r head M0 bound : Nat}
    {bankS3 bank2D : Nat → List Nat} {tailGroups : List (Nat × Nat)}
    {lvls : List (Bool × Nat × List Nat × Nat)}
    (hstr : 3 * k + 1 < stride) (hw : 1 ≤ w2d)
    (hbanks : ∀ s ∈ head :: expandGroups tailGroups, JointBankFactsK stride w2d bankS3 bank2D s)
    (hchain : EnvDAGChain w2d (stride * (3 * k + 1)) (win2DKernel k stride w2d r)
      (fun s => stride * s) tauOf bank2D (head :: expandGroups tailGroups) 0 M0 lvls)
    (hlvls : lvls.map (fun l => (l.1, l.2.2.1)) =
      (true, bankS3 head) :: (groupNewFlags tailGroups).map (fun p => (p.1, bank2D p.2)))
    (hM0lt : M0 < 2 ^ w2d)
    (hbnb : bnbFast (2 ^ w2d - 1) bound lvls 0 1 = true)
    (bs : List (Fin 9)) (m : Fin 9 → ColorCounts) (e : Word)
    (hbs : bs.length = 3 * k + 1) (he : e.length = 3 * k + 1)
    (hperm : (head :: expandGroups tailGroups).Perm (shapeOf fun b => bs.count b))
    (hm : ∀ b, m b ∈ balancedOf (bs.count b)) :
    count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) ≤ bound := by
  have hs1 : 1 ≤ stride := by omega
  let tail := expandGroups tailGroups
  let nz := (List.finRange 9).filter fun b => bs.count b != 0
  have hnz_perm : (head :: tail).Perm (nz.map fun b => bs.count b) :=
    hperm.trans (nonzero_blocks_perm_shapeOf (fun b => bs.count b)).symm
  obtain ⟨bs', hbs'_perm, hbs'_map⟩ := forall2_of_perm_match hnz_perm
  cases bs' with
  | nil => simp at hbs'_map
  | cons b0 btail =>
    simp only [List.map_cons, List.cons.injEq] at hbs'_map
    rcases hbs'_map with ⟨hb0, hbtail⟩
    let cs0 := List.zip bs e
    have hcs0_fst : cs0.map Prod.fst = bs := map_fst_zip_eq (by rw [hbs, he])
    have hwc0 : wordCounts (esub b0 cs0) ∈ simplex head := by
      rcases h : wordCounts (esub b0 cs0) with ⟨x, y, z⟩
      rw [mem_simplex]
      have ht := wordCounts_total (esub b0 cs0)
      rw [h, esub_length_count, hcs0_fst, hb0] at ht
      exact ht
    obtain ⟨sgn, δ, hs3mem⟩ := (hbanks head List.mem_cons_self).s3 (m b0) (hb0 ▸ hm b0) _ hwc0
    let m' : Fin 9 → ColorCounts := fun b => if sgn then negCounts (m b) else m b
    let e' : Word := shiftWord δ (if sgn then negWord e else e)
    have he'_len : e'.length = 3 * k + 1 := by
      simp only [e', shiftWord_length]; cases sgn <;> simp [negWord_length, he]
    have hm' : ∀ b, m' b ∈ balancedOf (bs.count b) := fun b => by
      simp only [m']; cases sgn; exact hm b; exact negCounts_mem_balancedOf (hm b)
    have hcnt_eq : count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) =
        count (fun w => inS bs m' w && badWord k (r + 4) e' w) (words (3 * k + 1)) := by
      simp only [m', e']
      cases sgn
      · simp only [Bool.false_eq_true, ite_false]
        apply count_congr_mem; intro w _; rw [badWord_shiftWord]
      · simp only [ite_true]
        rw [count_bad_negWord]
        apply count_congr_mem; intro w _; rw [badWord_shiftWord]
    rw [hcnt_eq]
    let cs := List.zip bs e'
    have hfst : cs.map Prod.fst = bs := map_fst_zip_eq (by rw [hbs, he'_len])
    have hsnd : cs.map Prod.snd = e' := map_snd_zip_eq (by rw [hbs, he'_len])
    have hlen : cs.length = 3 * k + 1 := by rw [List.length_zip, hbs, he'_len, Nat.min_self]
    rw [← hfst, ← hsnd, count_total_bad_colsK k stride r hstr cs m' hlen]
    have hzip_map : ∀ (f : Digit → Digit) (l1 : List (Fin 9)) (l2 : Word),
        List.zip l1 (l2.map f) = (List.zip l1 l2).map (fun q => (q.1, f q.2)) := by
      intro f l1
      induction l1 with
      | nil => intro l2; cases l2 <;> rfl
      | cons a as ih =>
        intro l2
        cases l2 with
        | nil => rfl
        | cons x xs =>
          show (a, f x) :: List.zip as (xs.map f) = (a, f x) :: (List.zip as xs).map (fun q => (q.1, f q.2))
          rw [ih]
    have hwc_b0 : wordCounts (esub b0 cs) =
        shiftCounts δ (if sgn then negCounts (wordCounts (esub b0 cs0)) else wordCounts (esub b0 cs0)) := by
      simp only [cs, e', shiftWord]
      rw [hzip_map, esub_shift, wordCounts_shiftWord]
      congr 1
      cases sgn
      · rfl
      · simp only [ite_true, negWord]; rw [hzip_map, esub_negWord, wordCounts_neg]; rfl
    let mkD : Fin 9 → List Nat := fun b => distJK stride (m' b) (wordCounts (esub b cs))
    have hsub_len : ∀ b, (esub b cs).length = bs.count b := fun b => by rw [esub_length_count, hfst]
    have hP0_mem : enc (2 ^ w2d) (mkD b0) ∈ bankS3 head := by
      simp only [mkD, m', hwc_b0]; exact hs3mem
    have hP0_lt : (mkD b0).length = stride * head + 1 ∧ (mkD b0).sum = tauOf head :=
      ⟨by simp [mkD, distJK_length, wordCounts_total, hsub_len, hb0],
       by simp only [mkD, distJK_sum hs1, wordCounts_total, hsub_len, hb0]
          exact multinomial_of_mem_balancedOf (hb0 ▸ hm' b0)⟩
    have hblock : ∀ b : Fin 9, bs.count b ∈ head :: tail →
        enc (2 ^ w2d) (mkD b) ∈ bank2D (bs.count b) ∧
        (mkD b).length = stride * bs.count b + 1 ∧ (mkD b).sum = tauOf (bs.count b) := by
      intro b hmem
      have hwc : wordCounts (esub b cs) ∈ simplex (bs.count b) := by
        rcases h : wordCounts (esub b cs) with ⟨x, y, z⟩
        rw [mem_simplex]; have ht := wordCounts_total (esub b cs); rw [h, hsub_len] at ht; exact ht
      refine ⟨(hbanks _ hmem).mem (m' b) (hm' b) _ hwc, ?_, ?_⟩
      · simp [mkD, distJK_length, wordCounts_total, hsub_len]
      · simp only [mkD, distJK_sum hs1, wordCounts_total, hsub_len]
        exact multinomial_of_mem_balancedOf (hm' b)
    have htail_all : Forall2
        (fun s P => enc (2 ^ w2d) P ∈ bank2D s ∧ P.length = stride * s + 1 ∧ P.sum = tauOf s)
        tail (btail.map mkD) := by
      have hgen : ∀ (bs_l : List (Fin 9)) (sz_l : List Nat),
          bs_l.map (fun b => bs.count b) = sz_l →
          (∀ s ∈ sz_l, s ∈ head :: tail) →
          Forall2 (fun s P => enc (2 ^ w2d) P ∈ bank2D s ∧ P.length = stride * s + 1 ∧ P.sum = tauOf s)
            sz_l (bs_l.map mkD) := by
        intro bs_l
        induction bs_l with
        | nil => intro sz_l h _; cases h; exact Forall2.nil
        | cons x xs ih =>
          intro sz_l h hall
          cases sz_l with
          | nil => simp at h
          | cons s ss =>
            simp only [List.map_cons, List.cons.injEq] at h
            rcases h with ⟨hxs, hss⟩
            rw [List.map_cons]
            refine Forall2.cons ?_ (ih ss hss fun t ht => hall t (List.mem_cons_of_mem _ ht))
            have hb := hblock x (hxs ▸ hall s List.mem_cons_self)
            rwa [hxs] at hb
      exact hgen btail tail hbtail (fun s hs => List.mem_cons_of_mem _ hs)
    cases lvls with
    | nil => simp at hlvls
    | cons l0 lrest =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hlvls
      rcases l0 with ⟨isNew0, sh0, bnk0, Rn0⟩
      rcases hlvls with ⟨⟨rfl, rfl⟩, hlrest⟩
      have htail_mem : Forall2 (fun s P => enc (2 ^ w2d) P ∈ bank2D s) tail (btail.map mkD) :=
        forall2_imp (fun _ _ h => h.1) htail_all
      have htail_len : Forall2 (fun s P => P.length = stride * s + 1 ∧ P.sum = tauOf s)
          tail (btail.map mkD) := forall2_imp (fun _ _ h => h.2) htail_all
      obtain ⟨Ps', hPs'_perm, hPs'_R, hPs'_sel⟩ := exists_perm_selK_groups tailGroups lrest (btail.map mkD)
        hlrest htail_mem
      have hcs_eq : ∀ c, (jointColsK stride m' cs).getD c 0 = (convNest (mkD b0 :: Ps')).getD c 0 := by
        intro c
        rw [convNest_filter_nonzero cs m' (by simpa [hfst] using hm') c]
        simp only [hfst]
        exact (convNest_perm (hbs'_perm.map mkD) c).trans
          (convNest_perm (List.Perm.cons (mkD b0) hPs'_perm) c)
      rw [ip_congr_left (fun c _ => hcs_eq c)]
      have hsel_all : SelK ((true, sh0, bankS3 head, Rn0) :: lrest) 0 ((mkD b0 :: Ps').map (enc (2 ^ w2d))) := by
        simp only [List.map_cons, SelK, ite_true]
        refine ⟨hP0_mem, Nat.zero_le _, ?_⟩
        -- `lrest` starts with `true` (or is `[]`), so `SelK lrest (enc (mkD b0))` equals `SelK lrest 0`
        cases hlr : lrest with
        | nil =>
          rw [hlr] at hPs'_sel
          cases hps : Ps' with | nil => trivial | cons _ _ => rw [hps] at hPs'_sel; cases hPs'_sel
        | cons r0 rs =>
          rw [hlr] at hlrest hPs'_sel
          have hhead_true : ∀ gs' : List (Nat × Nat),
              groupNewFlags gs' = [] ∨ ∃ s' t', groupNewFlags gs' = (true, s') :: t' := by
            intro gs'
            induction gs' with
            | nil => exact Or.inl rfl
            | cons g rest' ih =>
              rcases g with ⟨s', c'⟩
              cases c' with | zero => simpa [groupNewFlags] using ih | succ _ => exact Or.inr ⟨s', _, rfl⟩
          rcases hhead_true tailGroups with he | ⟨s', t', he⟩
          · simp [he] at hlrest
          · rw [he] at hlrest
            simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hlrest
            rcases r0 with ⟨isNew1, sh1, bnk1, Rn1⟩
            rcases hlrest.1 with ⟨rfl, _⟩
            cases hps : Ps' with
            | nil => rw [hps] at hPs'_sel; cases hPs'_sel
            | cons x xs =>
              rw [hps] at hPs'_sel
              simpa [SelK] using hPs'_sel
      exact bnbFast_sound hw (winWK_length k stride r) (winWK_lt k stride r w2d hw)
        hchain hM0lt hbnb (Forall2.cons hP0_lt (hPs'_R _ htail_len))
        (by simpa using hPs'_R _ htail_mem) hsel_all

/-- Bridge: any Tranche-4 `Tokushige1DEnv.Env1DCert` gives `ShapeCertified k c.shape`! -/
theorem shapeCertified_of_env1DCert {k : Nat} {bankOf : Nat → List Nat} {winKernels : List Nat}
    {c : Env1DCert} (hker : winKernels = win1DKernels k)
    (hok : env1DCertOK k bankOf winKernels c = true)
    (hbanks : ∀ s, 1 ≤ s → s ≤ Tokushige7.maxPart → BankFacts bankOf s) :
    ShapeCertified k c.shape := by
  have hok' := hok
  simp only [env1DCertOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
  have hlen : c.envs.length = 2 * k - 3 := hok'.1.1.1.1.2
  have h3 : 3 * c.bounds.sum < c.mass := hok'.1.2
  intro bs m hbs hsh hm
  refine ⟨c.bounds.map (3 * ·), ?_, ?_, ?_⟩
  · simp [Env1DCert.bounds, hlen]
  · have hsum_map : (c.bounds.map (3 * ·)).sum = 3 * c.bounds.sum := by
      clear h3 hlen hok hok'
      induction c.bounds with
      | nil => rfl
      | cons x xs ih => simp [ih, Nat.mul_add]
    rw [hsum_map, ← hbs, count_inS_eq_shape_mass bs m hm, hsh]
    exact h3
  · intro r hr e he
    have hget : (c.bounds.map (3 * ·)).getD r 0 = 3 * c.bounds.getD r 0 := by
      have hrb : r < c.bounds.length := by simp [Env1DCert.bounds, hlen, hr]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hrb]
    rw [hget]
    refine count_badWord_le_three_mul_1D k r bs m e hbs he (c.bounds.getD r 0) fun d => ?_
    let cs := List.zip bs (shiftWord d e)
    have hfst : cs.map Prod.fst = bs := map_fst_zip_eq (by rw [hbs, shiftWord_length, he])
    have hwc : ∀ b, wordCounts (esub b cs) ∈ simplex (bs.count b) := fun b => by
      rcases h : wordCounts (esub b cs) with ⟨x, y, z⟩
      rw [mem_simplex]
      have ht := wordCounts_total (esub b cs)
      rw [h, esub_length_count, hfst] at ht
      exact ht
    exact (env1DCert_sound hker hok hbanks (fun b => bs.count b) hsh m
      (fun b => wordCounts (esub b cs)) hm hwc).2 r hr

/-- Assemble `ShapeCertified k sh` from a list of `2 * k - 3` per-window bounds (each proved via
`win2D_bound_of_dag0`, `win2D_bound_of_bnb`, or `win1D_bound_of_dag`). -/
theorem shapeCertified_of_bounds {k : Nat} {sh bounds : List Nat}
    (hlen : bounds.length = 2 * k - 3)
    (hsum : bounds.sum < (sh.map tauOf).prod)
    (hwin : ∀ (bs : List (Fin 9)) (m : Fin 9 → ColorCounts),
      bs.length = 3 * k + 1 →
      shapeOf (fun b => bs.count b) = sh →
      (∀ b, m b ∈ balancedOf (bs.count b)) →
      ∀ r, r < 2 * k - 3 → ∀ e : Word, e.length = 3 * k + 1 →
        count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) ≤ bounds.getD r 0) :
    ShapeCertified k sh := by
  intro bs m hbs hsh hm
  refine ⟨bounds, hlen, ?_, hwin bs m hbs hsh hm⟩
  rw [← hbs, count_inS_eq_shape_mass bs m hm, hsh]
  exact hsum

/-- **`Statement k` for any ordinary profile whose shape is `ShapeCertified k`.** -/
theorem statement_of_shapeCertified_ordinary {k : Nat} (hk : 2 ≤ k)
    (u : Fin (3 * k + 1) → Word) (hu : ∀ j, (u j).length = 3 * k + 1)
    (hcert : ShapeCertified k (shapeOf (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)))) :
    Solvable k u := by
  let u0 := u ⟨0, by omega⟩
  have hl : ∀ j, (ctrOf u u0 j).length = 3 * k + 1 := ctrOf_length u u0 hu (hu _)
  have hv : ∀ j, (vOf (ctrOf u u0) j).length = 3 * k + 1 := fun j => by
    rw [vOf, differences_length _ _ (by rw [hl, hl])]; exact hl 0
  have hc0 : ctrOf u u0 0 = u ⟨0, by omega⟩ := by simp [ctrOf]
  have hc1 : ctrOf u u0 1 = u ⟨1, by omega⟩ := by
    simp only [ctrOf, show 1 < 3 * k + 1 by omega, ↓reduceDIte]
  have hc2 : ctrOf u u0 2 = u ⟨2, by omega⟩ := by
    simp only [ctrOf, show 2 < 3 * k + 1 by omega, ↓reduceDIte]
  let v2 := vOf (ctrOf u u0) 1
  let v3 := vOf (ctrOf u u0) 2
  have h1 : v2.length = v3.length := by rw [hv, hv]
  have hn : profile (ctrOf u u0 0) (ctrOf u u0 1) (ctrOf u u0 2) =
      fun t => (typesOf v2 v3).count t := rfl
  let bs := typesOf v2 v3
  have hbs : bs.length = 3 * k + 1 := by
    show (typesOf v2 v3).length = 3 * k + 1
    rw [typesOf_length v2 v3 h1, hv]
  have hN : BalancedNine.N (profile (ctrOf u u0 0) (ctrOf u u0 1) (ctrOf u u0 2)) = 3 * k + 1 := by
    rw [profile_total _ _ _ (by rw [hl, hl]) (by rw [hl, hl]), hl]
  obtain ⟨hist, htot, hbal, hbands⟩ := TernaryPhaseBridge.balanced_prefix_all_k _ k hN
  have hm : ∀ b, histC hist b ∈ balancedOf (bs.count b) := histC_mem hist _ htot hbal
  have hsh : shapeOf (fun b => bs.count b) =
      shapeOf (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) := by
    rw [← hn, hc0, hc1, hc2]
  obtain ⟨bounds, hblen, hsum, hbad⟩ := hcert bs (histC hist) hbs hsh hm
  obtain ⟨w, hw, hg⟩ := exists_good_word_total_of k (ctrOf u u0) hl (inS bs (histC hist))
    (first_three_hist k (ctrOf u u0) hl hist hbands)
    bounds (by omega) (fun r hr => hbad r (by omega) _ (hv _)) hsum
  exact ⟨w, hw, statement_witness k u hu w hw hg⟩

/-- **`Statement k` for any coalescing `(β, φ)` into blocks of a `ShapeCertified k` shape.** -/
theorem statement_of_shapeCertified_blocks {k : Nat} (hk : 2 ≤ k)
    (u : Fin (3 * k + 1) → Word) (hu : ∀ j, (u j).length = 3 * k + 1)
    (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat)
    (hcert : ShapeCertified k
      (shapeOf (blockSize (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) β)))
    (hband : FirstBands k (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) β
      (fun b => balVec
        (blockSize (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) β b) (φ b))) :
    Solvable k u := by
  let u0 := u ⟨0, by omega⟩
  have hl : ∀ j, (ctrOf u u0 j).length = 3 * k + 1 := ctrOf_length u u0 hu (hu _)
  have hv : ∀ j, (vOf (ctrOf u u0) j).length = 3 * k + 1 := fun j => by
    rw [vOf, differences_length _ _ (by rw [hl, hl])]; exact hl 0
  have hc0 : ctrOf u u0 0 = u ⟨0, by omega⟩ := by simp [ctrOf]
  have hc1 : ctrOf u u0 1 = u ⟨1, by omega⟩ := by
    simp only [ctrOf, show 1 < 3 * k + 1 by omega, ↓reduceDIte]
  have hc2 : ctrOf u u0 2 = u ⟨2, by omega⟩ := by
    simp only [ctrOf, show 2 < 3 * k + 1 by omega, ↓reduceDIte]
  let v2 := vOf (ctrOf u u0) 1
  let v3 := vOf (ctrOf u u0) 2
  have h1 : v2.length = v3.length := by rw [hv, hv]
  have hprof : profile (ctrOf u u0 0) (ctrOf u u0 1) (ctrOf u u0 2) =
      profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) := by rw [hc0, hc1, hc2]
  let bs := (typesOf v2 v3).map β
  have hbs : bs.length = 3 * k + 1 := by
    show ((typesOf v2 v3).map β).length = 3 * k + 1
    rw [List.length_map, typesOf_length v2 v3 h1, hv]
  have hcnt : ∀ b, bs.count b =
      blockSize (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) β b := by
    intro b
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
          intro t; by_cases hp : β t = b <;> by_cases ht : t₀ = t <;> simp [hp, ht]
        rw [sum9_congr e1, sum9_add, sum9_single]
        by_cases hb : β t₀ = b <;> simp [hb]
    rw [← hprof]
    exact key (typesOf v2 v3)
  let m : Fin 9 → ColorCounts := fun b => balVec (bs.count b) (φ b)
  have hm : ∀ b, m b ∈ balancedOf (bs.count b) := fun b => balVec_mem _ _
  have hm_eq : m = fun b => balVec
      (blockSize (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) β b) (φ b) := by
    funext b; simp only [m, hcnt]
  have hsh : shapeOf (fun b => bs.count b) =
      shapeOf (blockSize (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) β) := by
    congr 1; funext b; exact hcnt b
  obtain ⟨bounds, hblen, hsum, hbad⟩ := hcert bs m hbs hsh hm
  have hband' : FirstBands k (profile (ctrOf u u0 0) (ctrOf u u0 1) (ctrOf u u0 2)) β m := by
    rw [hprof, hm_eq]; exact hband
  obtain ⟨w, hw, hg⟩ := exists_good_word_total_of k (ctrOf u u0) hl (inS bs m)
    (first_three_blocks k (ctrOf u u0) hl β m hband')
    bounds (by omega) (fun r hr => hbad r (by omega) _ (hv _)) hsum
  exact ⟨w, hw, statement_witness k u hu w hw hg⟩

end TokushigeJointK

