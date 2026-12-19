import MathProofs.DyadicRank.WordProjection
import MathProofs.DyadicRank.LeafTally

/-! The support probes of the sparse plan on tallied integers. A Gram entry of
a batch is the tally of its overlap: one stored membership bit per element of
the left support, one product by one per element and one addition per element
after the first. The ring operations of all Gram entries of a plan are at most
twice its membership tests `tests`, which MergeTree and Routing bound by the
first term of the allowance. at the column price of a count, `⌈log₂ W⌉+2`
columns per operation, the Gram entries of the plans of both orientations at
every split of a host stay within the probe rate times the input length times
the word rate of WordBasis. The membership bits are supplied by the route:
each membership test reads a membership trie, at `height |V| + 1` nodes per
read as in Section 14 and one column per node, and the reads stay within the
same first term of the probe rate together with the tallies. -/
noncomputable section
namespace DyadicRank.Sparse
open Finset Matrix Hier
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]

/-- The column price of one ring operation on counts at most `W`. A sum of
two such counts is exact in `⌈log₂ W⌉+1` columns by `Bits.adc`. -/
def countColumns (W : ℕ) : ℕ := Nat.clog 2 W + 2

theorem adc_columns (W x y : ℕ) (hx : x ≤ W) (hy : y ≤ W) :
    Bits.adc (Nat.clog 2 W + 1) x y 0 = (x + y, Nat.clog 2 W + 1) ∧
      (Bits.adc (Nat.clog 2 W + 1) x y 0).2 ≤ countColumns W := by
  have hW : W ≤ 2 ^ Nat.clog 2 W := Nat.le_pow_clog (by decide) W
  have hpow : 0 < 2 ^ Nat.clog 2 W := Nat.two_pow_pos _
  have h := Bits.adc_spec (Nat.clog 2 W + 1) x y 0 (by rw [pow_succ]; omega)
    (by rw [pow_succ]; omega) (by decide)
  exact ⟨h, by rw [h]; unfold countColumns; omega⟩

/-- The overlap of two rows as a tally on the integers. The membership bits
of the right support are stored values. -/
def overlapT (R : I → Finset J) (i j : I) : Tallied ℤ :=
  sumT (R i) fun k => mulT ⟨1, 0⟩ ⟨if k ∈ R j then 1 else 0, 0⟩

omit [DecidableEq I] [Fintype J] in
theorem overlapT_val (R : I → Finset J) (i j : I) : (overlapT R i j).val = overlap R i j := by
  simp [overlapT, sumT_val, mulT, overlap]

omit [DecidableEq I] [Fintype J] in
/-- One product by one per element of the left support and one addition per
element after the first. -/
theorem overlapT_ops (R : I → Finset J) (i j : I) :
    (overlapT R i j).ops = (R i).card + ((R i).card - 1) := by
  simp [overlapT, sumT_ops, mulT]

omit [DecidableEq I] [Fintype J] in
theorem overlapT_ops_le (R : I → Finset J) (i j : I) :
    (overlapT R i j).ops ≤ 2 * (R i).card := by
  rw [overlapT_ops]
  omega

/-- The Gram matrix of a batch on tallied values. -/
def gramT (R : I → Finset J) (s : Finset I) : Matrix s s (Tallied ℤ) :=
  Matrix.of fun i j => overlapT R i.val j.val

omit [DecidableEq I] [Fintype J] in
theorem gramT_val (R : I → Finset J) (s : Finset I) :
    (gramT R s).map Tallied.val = gram R s := by
  ext i j
  simp [gramT, overlapT_val, gram]

/-- The ring operations of the Gram entries of one batch. -/
def gramOps (R : I → Finset J) (s : Finset I) : ℕ :=
  ∑ i ∈ s, ∑ j ∈ s, (overlapT R i j).ops

omit [DecidableEq I] [Fintype J] in
/-- The Gram entries of a batch take at most two ring operations per
membership test of the batch. -/
theorem gramOps_le (R : I → Finset J) (s : Finset I) :
    gramOps R s ≤ 2 * probes R s := by
  unfold gramOps probes mass
  calc (∑ i ∈ s, ∑ j ∈ s, (overlapT R i j).ops)
      ≤ ∑ i ∈ s, ∑ j ∈ s, 2 * (R i).card :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => overlapT_ops_le R i j
    _ = ∑ i ∈ s, s.card * (2 * (R i).card) := by
      apply sum_congr rfl
      intro i _
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ = 2 * (s.card * ∑ i ∈ s, (R i).card) := by
      simp only [← Finset.mul_sum]
      ring

variable [Fintype I]

/-- The ring operations of the Gram entries of all batches of a plan. -/
def gramBill (R : I → Finset J) (p : Plan I) : ℕ := (p.batches.map (gramOps R)).sum

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- The Gram entries of all batches of a plan take at most twice its
membership tests. -/
theorem gramBill_le (R : I → Finset J) (p : Plan I) :
    gramBill R p ≤ 2 * tests R p := by
  unfold gramBill tests
  induction p.batches with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := gramOps_le R s
    omega

/-- The membership tests of the plan in natural numbers. -/
theorem plan_tests_card (R : I → Finset J) (o : Order I) (r : ℕ)
    (hr : (data R).rank ≤ r) (hr' : 1 ≤ r) :
    tests R (plan R o) ≤ (depth o + 1) * (2 * r * mass R univ) := by
  have h := plan_tests R o r hr hr'
  exact_mod_cast h

/-- The ring operations of the Gram entries of all batches of the plan: at
most `(depth+1)·4r` times the support mass. -/
theorem gramBill_plan_le (R : I → Finset J) (o : Order I) (r : ℕ)
    (hr : (data R).rank ≤ r) (hr' : 1 ≤ r) :
    gramBill R (plan R o) ≤ (depth o + 1) * (4 * r * mass R univ) :=
  calc gramBill R (plan R o) ≤ 2 * tests R (plan R o) := gramBill_le R _
    _ ≤ 2 * ((depth o + 1) * (2 * r * mass R univ)) :=
      Nat.mul_le_mul_left _ (plan_tests_card R o r hr hr')
    _ = (depth o + 1) * (4 * r * mass R univ) := by ring

/-- The Gram entries of all batches of the plan, at the column price of a
count at most `W`: at most twice the membership tests times `⌈log₂ W⌉+2`. -/
theorem gramBill_columns_le (R : I → Finset J) (o : Order I) :
    gramBill R (plan R o) * countColumns (limit J) ≤
      2 * tests R (plan R o) * countColumns (limit J) :=
  Nat.mul_le_mul_right _ (gramBill_le R (plan R o))

omit [Fintype I] [DecidableEq I] in
/-- The word width of WordBasis is at least one. -/
theorem wordWidth_pos (n W : ℕ) : 1 ≤ Bits.wordWidth n W := by
  have h1 : 0 < (n+1) * logs n W + 1 := Nat.succ_pos _
  have h2 : 0 < Nat.clog 2 ((n+1) * logs n W + 1) + 1 := Nat.succ_pos _
  have h3 : 1 < searchLimit ((n+1) * logs n W) := by
    unfold searchLimit
    rw [mul_assoc]
    have h5 := Nat.mul_pos h1 h2
    omega
  have h4 := Nat.clog_pos (b := 2) (by decide) h3
  unfold Bits.wordWidth
  omega

omit [Fintype I] [DecidableEq I] in
/-- One cube of the word rate pays for two operations on counts at most `W`. -/
theorem gramRate_two (n W : ℕ) (hW : 1 ≤ W) :
    2 * (Nat.clog 2 W + 2) ≤ Bits.gramRate n W := by
  have hb := wordWidth_pos n W
  have hk : 1 ≤ Nat.clog 2 (W+1) := Nat.clog_pos (by decide) (by omega)
  have hmono : Nat.clog 2 W ≤ Nat.clog 2 (W+1) := Nat.clog_mono_right 2 (Nat.le_succ _)
  have h8 : 8 * Nat.clog 2 (W+1) ≤ 4 * (Bits.wordWidth n W + 1) * Nat.clog 2 (W+1) := by
    have h : 2 * Nat.clog 2 (W+1) ≤ (Bits.wordWidth n W + 1) * Nat.clog 2 (W+1) :=
      Nat.mul_le_mul_right _ (by omega)
    calc 8 * Nat.clog 2 (W+1) = 4 * (2 * Nat.clog 2 (W+1)) := by ring
      _ ≤ 4 * ((Bits.wordWidth n W + 1) * Nat.clog 2 (W+1)) := Nat.mul_le_mul_left _ h
      _ = 4 * (Bits.wordWidth n W + 1) * Nat.clog 2 (W+1) := by ring
  unfold Bits.gramRate Bits.perCube
  omega

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The ring operations of the Gram entries of the plan of one directed cut. -/
def cutProbes (N : V → List V) (s t : Finset V) : ℕ :=
  gramBill (support N s t) (plan (support N s t) (listing s))

theorem cutProbes_le (N : V → List V) (s t : Finset V) :
    cutProbes N s t ≤ 2 * cutTests N s t :=
  gramBill_le (support N s t) (plan (support N s t) (listing s))

/-- The ring operations of the Gram entries of the plans of both
orientations at every split. -/
def probesWords (N : V → List V) : ℕ → List V → ℕ
  | 0, _ => 0
  | d+1, vs =>
    let l := left vs
    let r := right vs
    probesWords N d l + probesWords N d r +
      cutProbes N l.toFinset r.toFinset + cutProbes N r.toFinset l.toFinset

/-- The Gram entries of the plans at every split take at most twice the
membership tests of the host. -/
theorem probesWords_le_tests (N : V → List V) (d : ℕ) (vs : List V) :
    probesWords N d vs ≤ 2 * testsWords N d vs := by
  induction d generalizing vs with
  | zero => simp [probesWords, testsWords]
  | succ d ih =>
    rw [probesWords, testsWords]
    have h₁ := cutProbes_le N (left vs).toFinset (right vs).toFinset
    have h₂ := cutProbes_le N (right vs).toFinset (left vs).toFinset
    have a := ih (left vs)
    have b := ih (right vs)
    omega

/-- The columns charged for the Gram entries of a host at rank bound `r`:
twice the membership tests of Routing at the column price of a count. -/
def probeColumns (N : V → List V) (r : ℕ) : ℕ :=
  2 * ((Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * (∑ i, (N i).length)) *
    countColumns (limit V)

/-- The Gram entries of the plans of a host, at the column price of a count,
stay within the probe columns. -/
theorem probesWords_columns (N : V → List V) (o : Order V) (r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices) :
    probesWords N (depth o) o.vertices * countColumns (limit V) ≤ probeColumns N r := by
  refine (Nat.mul_le_mul_right _ (probesWords_le_tests N (depth o) o.vertices)).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (testsWords_total N o r hr h))

omit [DecidableEq V] in
/-- The probe columns stay within the first term of the probe rate times the
input length times the word rate of WordBasis at `|V|+1`: two operations on
counts at most `max 1 |V|` fit one cube. -/
theorem probeColumns_le (N : V → List V) (r : ℕ) :
    ((probeColumns N r : ℕ) : ℝ) ≤
      ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) * ((∑ i, (N i).length : ℕ) : ℝ) *
        (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) := by
  have hg : 2 * countColumns (limit V) ≤ Bits.gramRate (Fintype.card V + 1) (limit V) :=
    gramRate_two _ _ (le_max_left _ _)
  have e : (probeColumns N r : ℕ) =
      ((Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * (∑ i, (N i).length)) *
        (2 * countColumns (limit V)) := by
    unfold probeColumns
    ring
  have hcast : (((Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * (∑ i, (N i).length) : ℕ) : ℝ) =
      ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) * ((∑ i, (N i).length : ℕ) : ℝ) := by
    push_cast
    ring
  calc ((probeColumns N r : ℕ) : ℝ)
      = (((Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * (∑ i, (N i).length) : ℕ) : ℝ) *
          ((2 * countColumns (limit V) : ℕ) : ℝ) := by
        rw [e]; push_cast; ring
    _ ≤ (((Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * (∑ i, (N i).length) : ℕ) : ℝ) *
          (Bits.gramRate (Fintype.card V + 1) (limit V) : ℕ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg) (by positivity)
    _ = ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) * ((∑ i, (N i).length : ℕ) : ℝ) *
          (Bits.gramRate (Fintype.card V + 1) (limit V) : ℕ) := by rw [← hcast]

/-! ### The trie lookups of the membership bits -/

/-- A read of a membership trie of identifiers below `n` inspects `height n + 1`
nodes (`Route.fetch_cost`). At one column per node, as in the route of
Section 14, the read costs at most `height n + 1` columns. -/
theorem readColumns_le {α : Type} {n : ℕ} (t : Route.Trie α) (x : Fin n) :
    (Route.fetch t x).2 ≤ Route.height n + 1 := by
  rw [Route.fetch_cost]

/-- The columns of the trie lookups of the membership bits of the plans of a
host at rank bound `r`: one read per membership test at `height |V| + 1`
columns, and at most `(⌈log₂|V|⌉+1)·2r` times the input length tests. -/
def lookupColumns (N : V → List V) (r : ℕ) : ℕ :=
  ((Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * (∑ i, (N i).length)) *
    (Route.height (Fintype.card V) + 1)

/-- The reads of the plans at every split, one per membership test, stay
within the lookup columns. -/
theorem testsWords_lookups (N : V → List V) (o : Order V) (r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices) :
    testsWords N (depth o) o.vertices * (Route.height (Fintype.card V) + 1) ≤
      lookupColumns N r :=
  Nat.mul_le_mul_right _ (testsWords_total N o r hr h)

omit [DecidableEq V] in
/-- Two operations on counts at most `W` and one read of a trie of at most
`n ≤ W` identifiers fit one cube of the word rate of WordBasis. -/
theorem gramRate_probes (n n' W : ℕ) (hn : n ≤ W) (hW : 1 ≤ W) :
    2 * countColumns W + (Nat.clog 2 n + 1) ≤ Bits.gramRate n' W := by
  have hb : 1 ≤ Bits.wordWidth n' W := wordWidth_pos n' W
  have hk : Nat.clog 2 W ≤ Nat.clog 2 (W+1) := Nat.clog_mono_right 2 (Nat.le_succ _)
  have hk1 : 1 ≤ Nat.clog 2 (W+1) := Nat.clog_pos (by decide) (by omega)
  have hn' : Nat.clog 2 n ≤ Nat.clog 2 W := Nat.clog_mono_right 2 hn
  have h1 : 8 * Nat.clog 2 (W+1) ≤ 4 * (Bits.wordWidth n' W + 1) * Nat.clog 2 (W+1) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold Bits.gramRate Bits.perCube countColumns
  omega

omit [DecidableEq V] in
/-- The tallies and the trie lookups of the Gram entries of a host together
stay within the first term of the probe rate times the input length times the
word rate of WordBasis at `|V|+1`: two operations on counts and one read fit
one cube. -/
theorem probesColumns_le (N : V → List V) (r : ℕ) :
    ((probeColumns N r + lookupColumns N r : ℕ) : ℝ) ≤
      ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) * ((∑ i, (N i).length : ℕ) : ℝ) *
        (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) := by
  have hg : 2 * countColumns (limit V) + (Nat.clog 2 (Fintype.card V) + 1) ≤
      Bits.gramRate (Fintype.card V + 1) (limit V) :=
    gramRate_probes _ _ _ (le_max_right _ _) (le_max_left _ _)
  have e : (probeColumns N r + lookupColumns N r : ℕ) =
      ((Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * (∑ i, (N i).length)) *
        (2 * countColumns (limit V) + (Nat.clog 2 (Fintype.card V) + 1)) := by
    unfold probeColumns lookupColumns Route.height
    ring
  have hcast : (((Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * (∑ i, (N i).length) : ℕ) : ℝ) =
      ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) * ((∑ i, (N i).length : ℕ) : ℝ) := by
    push_cast
    ring
  calc ((probeColumns N r + lookupColumns N r : ℕ) : ℝ)
      = (((Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * (∑ i, (N i).length) : ℕ) : ℝ) *
          ((2 * countColumns (limit V) + (Nat.clog 2 (Fintype.card V) + 1) : ℕ) : ℝ) := by
        rw [e]; push_cast; ring
    _ ≤ (((Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * (∑ i, (N i).length) : ℕ) : ℝ) *
          (Bits.gramRate (Fintype.card V + 1) (limit V) : ℕ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg) (by positivity)
    _ = ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) * ((∑ i, (N i).length : ℕ) : ℝ) *
          (Bits.gramRate (Fintype.card V + 1) (limit V) : ℕ) := by rw [← hcast]

omit [DecidableEq V] in
/-- The tallies and the trie lookups also stay within the first term of the
probe rate times the input length times the word rate of the plan of `|V|+1`. -/
theorem probesColumns_le_plan (N : V → List V) (r : ℕ) :
    ((probeColumns N r + lookupColumns N r : ℕ) : ℝ) ≤
      ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) * ((∑ i, (N i).length : ℕ) : ℝ) *
        (Bits.gramRate (Bits.planWidth (Fintype.card V + 1)) (limit V) : ℝ) :=
  (probesColumns_le N r).trans
    (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Route.rate_le (Fintype.card V + 1) (Bits.planWidth (Fintype.card V + 1))
        (limit V) (by unfold Bits.planWidth; omega)))
      (by positivity))

/-- The Gram entries of the plans of a host, at the column price of a count,
stay within the first term of the probe rate times the input length times the
word rate of WordBasis at `|V|+1`. -/
theorem probesWords_columns_le (N : V → List V) (o : Order V) (r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices) :
    ((probesWords N (depth o) o.vertices * countColumns (limit V) : ℕ) : ℝ) ≤
      ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) * ((∑ i, (N i).length : ℕ) : ℝ) *
        (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) :=
  (Nat.cast_le.mpr (probesWords_columns N o r hr h)).trans (probeColumns_le N r)

omit [DecidableEq V] in
/-- The probe part of the first line: the probe columns, the trie lookups and
the projection overlaps `r·m'` stay within the probe rate times the input
length, per cube of the word rate. -/
theorem probeLine_le (N : V → List V) (r : ℕ) :
    ((probeColumns N r + lookupColumns N r : ℕ) : ℝ) + (r:ℝ) * ((∑ i, (N i).length : ℕ) : ℝ) *
        (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) ≤
      probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) *
        (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) := by
  have heq : probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) =
      ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) * ((∑ i, (N i).length : ℕ) : ℝ) +
        (r:ℝ) * ((∑ i, (N i).length : ℕ) : ℝ) := by
    unfold probeRate
    ring
  rw [heq]
  conv_rhs => rw [add_mul]
  exact add_le_add (probesColumns_le N r) le_rfl

end DyadicRank.Sparse
