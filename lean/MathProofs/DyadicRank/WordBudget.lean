import MathProofs.DyadicRank.WordStrips
import MathProofs.DyadicRank.LeafTally

/-! The per-residue bound of Budget in residue words, with the plan of the
host and the reduction of its stored strips charged once. The plan — the Gram
entries of the plans of the host at the column price of a count, the trie
lookups of their membership bits (WordProbes) and the plans in words without
them (WordPlan and WordProjection) — depends on the host alone, not on the
characteristic or on the weights, so the signed run pays it once
(`planColumnsOf`). The stored strips are reduced to the words of every chosen
prime once for the whole run, per stored entry by the cheaper of one
remainder tree over the whole list and the direct reduction at every prime
on words (`sharedColumns`, WordStrips), and one residue at a prime then
costs the words of the strips formed from the shared reduction when there are
paths to evaluate, and the path construction and the tallied traversal of
LeafTally at the column price of one ring operation on words of `b` bits
(`residueColumns`), within `residueBudget`. The abstract budget pays the whole
plan at every residue; the word run pays the plan once and the shared
reduction once. The words of the strips of the residues take at most a quarter
of the plan part of the abstract budget (`conversionBudget_le`), the shared
reduction by the direct reduction at most another quarter per residue
(`sharedColumns_direct_le`), since both are one cube of the word rate per
stored entry, and by the remainder tree at most half of it once
(`sharedColumns_le`). So the signed run, the plan once, the shared reduction
once and the residues of at most `T ≥ 2` primes (`runColumns`), stays within
`T` times the abstract budget at the schoolbook exponent times any rate above
the word rate of the plan and the residue cube rate at the magnitude of the
stored entries (`runColumns_le_budget`); a rate above the cube rate and above
twice the rank bound times the columns of the tree over the row rate gives
the same bound for the tree alone (`runColumns_le_budget_tree`). The exact
signed total over all selected primes is unchanged. -/
noncomputable section
namespace DyadicRank.Hier
open Sparse Finset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The traversal rate at the schoolbook exponent is the natural-number form of
LeafTally. -/
theorem traversalRate_three (d p R : ℕ) :
    traversalRate d p R 3 = ((p + 3 + d * (2 * (10 * p + 20) * R ^ p + 3) : ℕ) : ℝ) := by
  have h := countT_rate d p R 1
  simpa [one_mul] using h.symm

/-- The closed form of the first line: the probe columns with the trie lookups
and the probe-free price of the plans of the host in words. It bounds the
columns of the plan. -/
def planColumns (o : Order V) (N : V → List V) (r : ℕ) : ℝ :=
  (probeColumns N r + lookupColumns N r : ℝ) +
    ((r:ℝ) * ((∑ i, (N i).length : ℕ) : ℝ) +
      rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) *
      (Bits.gramRate (Bits.planWidth (Fintype.card V + 1)) (limit V) : ℝ)

/-- The columns of the plan of the host: the Gram entries of the plans at the
column price of a count, the trie lookups of their membership bits at one
column per node of a read, and the plans in words without them. The plan
depends on the host alone, not on the characteristic or on the weights, so a
run of several residues pays it once. -/
def planColumnsOf (o : Order V) (N : V → List V) : ℕ :=
  probesWords N (depth o) o.vertices * countColumns (limit V) +
    testsWords N (depth o) o.vertices * (Route.height (Fintype.card V) + 1) +
    pricesWords N (depth o) o.vertices

/-- The columns of the words of the stored strips of the host at a residue at
rank bound `r` on words of `b` bits, formed from the shared reduction: nothing
without a path to evaluate, and otherwise one cube of the word rate at the
magnitude of the stored entries per stored entry, `r` times the vertices times
the depth. -/
def conversionBudget (b : ℕ) (o : Order V) (ks : List (Weights V)) (r : ℕ) : ℕ :=
  if ks = [] then 0 else Bits.perCube b (entryBits V r) * (r * o.vertices.length * depth o)

set_option linter.unusedVariables false in
/-- The residue part of the word budget: the conversion of the stored strips
into words, when there are paths to evaluate, and the path construction and
the tallied traversal at the column price of one ring operation on words of
`b` bits. It takes the host for a uniform signature and does not depend on it. -/
def residueBudget (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (r R : ℕ) : ℝ :=
  ((conversionBudget b o ks r : ℕ) : ℝ) +
    ((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) * (opColumns b : ℝ) +
    (o.vertices.length : ℝ) *
      ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ) *
      (opColumns b : ℝ)

theorem residueBudget_nonneg (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (r R : ℕ) : 0 ≤ residueBudget b o N ks r R := by
  unfold residueBudget
  positivity

/-- One cube of the word rate at any magnitude pays for one ring operation on
words of `b` bits. -/
theorem perCube_le_opColumns (b k : ℕ) : opColumns b ≤ Bits.perCube b k := by
  have h : opColumns b ≤ Bits.cellCost b := by
    unfold opColumns Bits.cellCost Bits.productCost
    nlinarith
  refine h.trans ?_
  unfold Bits.perCube
  omega

omit [Fintype V] [DecidableEq V] in
/-- Lifting the weights to a ring keeps the path count. -/
theorem liftPath_length (K : Type) [CommRing K] (ws : Weights V) :
    (liftPath K ws).length = ws.length := List.length_map _

private theorem paths_sum_le (o : Order V) (N : V → List V) {K : Type} [Field K] (ks : List (Weights V))
    (r R : ℕ)
    (h : bounded (host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) :
    (ks.map (fun ws => chainCost o (buildOver K N (depth o) o.vertices) (liftPath K ws))).sum ≤
      internal ks * o.vertices.length * pathRate (depth o) r R := by
  induction ks with
  | nil => simp [internal]
  | cons w ks ih =>
    have ht := ih (fun z hz => hf z (List.mem_cons_of_mem _ hz))
    have he := chainCost_le o _ _ r R (over_fits K N _ _ _ h) (by
      rw [liftPath_length]
      exact hf w List.mem_cons_self)
    rw [liftPath_length] at he
    simp only [internal, List.map_cons, List.sum_cons, add_mul]
    exact Nat.add_le_add he ht

/-- The columns of one residue at a prime `p` on words of `b` bits at rank
bound `r`: the conversion of the stored strips into words when there are
paths to evaluate, and the path construction and the tallied traversal at the
column price. The plan of the host is charged once by `planColumnsOf`. A
composite modulus costs nothing. -/
def residueColumns (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (r R p : ℕ)
    (u v : V → ℤ) : ℕ :=
  if h : p.Prime then
    have : Fact p.Prime := ⟨h⟩
    let a := buildOver (ZMod p) N (depth o) o.vertices
    (if ks = [] then 0 else stripColumns b (entryBits V r) N (depth o) o.vertices) +
      ((ks.map (fun ws => chainCost o a (liftPath (ZMod p) ws))).sum +
      (storedT o N R true (ks.map (liftPath (ZMod p))) (fun x => (u x : ZMod p))
        (fun x => (v x : ZMod p))).ops) * opColumns b
  else 0

/-- The tallied traversal of the residue has the value of the field run. -/
theorem residueTally_val (o : Order V) (N : V → List V) (ks : List (Weights V)) (R p : ℕ)
    (u v : V → ℤ) [Fact p.Prime] :
    (storedT o N R true (ks.map (liftPath (ZMod p))) (fun x => (u x : ZMod p))
      (fun x => (v x : ZMod p))).val = fieldOn true p o N R ks u v := by
  rw [storedT_val, fieldOn]

/-- The plans of a host in words without their Gram entries stay within the
probe-free first line of the word budget. -/
theorem pricesWords_line (o : Order V) (N : V → List V) (r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices) :
    ((pricesWords N (depth o) o.vertices : ℕ) : ℝ) ≤
      ((r:ℝ) * ((∑ i, (N i).length : ℕ) : ℝ) +
        rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) *
        (Bits.gramRate (Bits.planWidth (Fintype.card V + 1)) (limit V) : ℝ) :=
  (pricesWords_le N (depth o) o.vertices).trans
    (mul_le_mul_of_nonneg_right (totalElimPrice N o r 3 (by norm_num) hr h)
      (by positivity))

/-- The plan of the host stays within the closed-form first line of the word
budget: the tallies and the trie lookups within the probe columns and the
lookup columns. -/
theorem planColumnsOf_le (o : Order V) (N : V → List V) (r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices) :
    ((planColumnsOf o N : ℕ) : ℝ) ≤ planColumns o N r := by
  have hprobes : (((probesWords N (depth o) o.vertices * countColumns (limit V) : ℕ) : ℝ) +
      ((testsWords N (depth o) o.vertices * (Route.height (Fintype.card V) + 1) : ℕ) : ℝ)) ≤
      ((probeColumns N r : ℕ) : ℝ) + ((lookupColumns N r : ℕ) : ℝ) :=
    add_le_add (Nat.cast_le.mpr (probesWords_columns N o r hr h))
      (Nat.cast_le.mpr (testsWords_lookups N o r hr h))
  have hplan := pricesWords_line o N r hr h
  unfold planColumnsOf planColumns
  rw [Nat.cast_add, Nat.cast_add]
  exact add_le_add hprobes hplan

/-- Every residue at a prime on words of `b` bits stays within the residue
budget. -/
theorem residueColumns_le (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (r R p : ℕ)
    (u v : V → ℤ) (hR : 1 ≤ R)
    (h : bounded (host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) :
    ((residueColumns b o N ks r R p u v : ℕ) : ℝ) ≤ residueBudget b o N ks r R := by
  unfold residueColumns
  split
  · next hp =>
    have : Fact p.Prime := ⟨hp⟩
    have hpaths := paths_sum_le (K := ZMod p) o N ks r R h hf
    have htrav := storedT_ops_le (K := ZMod p) o N R r true (ks.map (liftPath (ZMod p)))
      (fun x => (u x : ZMod p)) (fun x => (v x : ZMod p)) hR h (fun ws hm => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
        rw [liftPath_length]
        exact hf z hz)
    rw [List.length_map] at htrav
    have hs : ((ks.map (fun ws => chainCost o (buildOver (ZMod p) N (depth o) o.vertices)
        (liftPath (ZMod p) ws))).sum +
        (storedT o N R true (ks.map (liftPath (ZMod p))) (fun x => (u x : ZMod p))
          (fun x => (v x : ZMod p))).ops) * opColumns b ≤
        (internal ks * o.vertices.length * pathRate (depth o) r R +
          o.vertices.length * (ks.length + 3 +
            depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3))) * opColumns b :=
      Nat.mul_le_mul_right _ (Nat.add_le_add hpaths htrav)
    have hs2 : ((((ks.map (fun ws => chainCost o (buildOver (ZMod p) N (depth o) o.vertices)
        (liftPath (ZMod p) ws))).sum +
        (storedT o N R true (ks.map (liftPath (ZMod p))) (fun x => (u x : ZMod p))
          (fun x => (v x : ZMod p))).ops) * opColumns b : ℕ) : ℝ) ≤
        (((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) * (opColumns b : ℝ) +
          (o.vertices.length : ℝ) *
            ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ) *
            (opColumns b : ℝ)) :=
      (Nat.cast_le.mpr hs).trans_eq (by push_cast; ring)
    have hc : (((if ks = [] then 0 else stripColumns b (entryBits V r) N (depth o) o.vertices : ℕ) : ℝ)) ≤
        ((conversionBudget b o ks r : ℕ) : ℝ) := by
      unfold conversionBudget
      split
      · exact le_rfl
      · exact Nat.cast_le.mpr (stripColumns_le b _ N r _ _ h)
    dsimp only
    unfold residueBudget
    simpa [add_assoc] using add_le_add hc hs2
  · rw [Nat.cast_zero]
    exact residueBudget_nonneg b o N ks r R

/-- The residues of a list of primes stay within their number times the
residue budget. -/
theorem residueColumns_sum_le (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (u v : V → ℤ) (r R : ℕ) (hR : 1 ≤ R)
    (h : bounded (host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) (ps : List ℕ) :
    ((ps.map (fun p => residueColumns b o N ks r R p u v)).sum : ℝ) ≤
      (ps.length : ℝ) * residueBudget b o N ks r R := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_succ]
    exact (add_le_add (residueColumns_le b o N ks r R p u v hR h hf) ih).trans_eq (by ring)

omit [DecidableEq V] in
/-- The stored entries of a host at a rank bound on `nd` places, one cube of
the word rate per stored entry, are within a quarter of the row rate on `nd`
places at any rate above the cube rate: the rank bound is within the
adjugate term of the row rate. -/
private theorem cubeRow_le (b nd : ℕ) (r : ℕ) (hr : 1 ≤ r) (g : ℝ)
    (hg : ((Bits.perCube b (entryBits V r) : ℕ) : ℝ) ≤ g) :
    ((r * nd * Bits.perCube b (entryBits V r) : ℕ) : ℝ) ≤
      rowRate V (Fintype.card V) r 3 * nd * g / 4 := by
  have hg0 : (0:ℝ) ≤ g := (Nat.cast_nonneg _).trans hg
  have hr2 : (1:ℝ) ≤ ((r:ℝ))^2 := by
    simpa using pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) ≤ (r:ℝ) by
      exact_mod_cast hr) 2
  have hr3 : ((r:ℝ)) ≤ ((r:ℝ))^3 := by
    calc ((r:ℝ)) = 1 * ((r:ℝ)) := by ring
      _ ≤ ((r:ℝ))^2 * ((r:ℝ)) := mul_le_mul_of_nonneg_right hr2 (Nat.cast_nonneg r)
      _ = ((r:ℝ))^3 := by ring
  have hlogs : (2:ℝ) ≤ logs (Fintype.card V + 1) (limit V) := by
    unfold logs
    exact_mod_cast (show 2 ≤ Nat.clog 2 (Fintype.card V + 1) + Nat.clog 2 (limit V) + 2 by omega)
  have hr30 : (0:ℝ) ≤ ((r:ℝ))^3 := by positivity
  have hr1 : (0:ℝ) ≤ (r:ℝ) := Nat.cast_nonneg r
  have hlogs0 : (0:ℝ) ≤ logs (Fintype.card V + 1) (limit V) := Nat.cast_nonneg _
  have hrow : ((4:ℝ) * (r:ℝ)) ≤ rowRate V (Fintype.card V) r 3 := by
    have h16 : ((4:ℝ) * (r:ℝ)) ≤ (16:ℝ) * ((r:ℝ))^3 := by nlinarith
    have h8 : ((16:ℝ)) * ((r:ℝ))^3 ≤ 8 * logs (Fintype.card V + 1) (limit V) * ((r:ℝ))^3 := by
      have h8' : 8 * ((2:ℝ)) ≤ 8 * logs (Fintype.card V + 1) (limit V) :=
        mul_le_mul_of_nonneg_left hlogs (by norm_num)
      have h8'' := mul_le_mul_of_nonneg_right h8' hr30
      nlinarith
    unfold rowRate
    rw [show (3:ℝ) = ((3:ℕ):ℝ) from rfl]
    simp only [Real.rpow_natCast]
    have hT1 : (0:ℝ) ≤ (Nat.clog 2 (Fintype.card V) + 1) * logs (Fintype.card V) (limit V) *
        (2 * (r:ℝ))^3 := by positivity
    have hT2 : (0:ℝ) ≤ 18 * logs (Fintype.card V + 1) (limit V) * ((r:ℝ))^3 := by positivity
    have hT3 : (0:ℝ) ≤
        143 * ((logs (Fintype.card V + 1) (limit V) : ℕ) : ℝ) ^ 2 * ((r:ℝ))^3 := by positivity
    nlinarith
  have h1 : (r:ℝ) ≤ rowRate V (Fintype.card V) r 3 / 4 := by
    rw [div_eq_mul_inv]
    nlinarith
  have h2 : (0:ℝ) ≤ ((nd : ℕ) : ℝ) * g := mul_nonneg (Nat.cast_nonneg _) hg0
  calc (((r * nd * Bits.perCube b (entryBits V r) : ℕ) : ℝ))
      = ((r:ℝ)) * ((nd : ℕ) : ℝ) * ((Bits.perCube b (entryBits V r) : ℕ) : ℝ) := by
        push_cast
        ring
    _ ≤ ((r:ℝ)) * ((nd : ℕ) : ℝ) * g :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = ((r:ℝ)) * (((nd : ℕ) : ℝ) * g) := by ring
    _ ≤ (rowRate V (Fintype.card V) r 3 / 4) * (((nd : ℕ) : ℝ) * g) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = rowRate V (Fintype.card V) r 3 * nd * g / 4 := by
        rw [div_eq_mul_inv]
        ring

theorem rowRate_pos (V : Type) [Fintype V] (n r : ℕ) (hr : 1 ≤ r) : 0 < rowRate V n r 3 := by
  have hr1 : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr
  have hr3 : (0:ℝ) < ((r:ℝ))^3 := pow_pos hr1 3
  have hl2 : (2:ℝ) ≤ logs (n+1) (limit V) := by
    unfold logs
    exact_mod_cast (by omega)
  have hterm : (0:ℝ) < 18 * logs (n+1) (limit V) * ((r:ℝ))^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hl2 hr3.le]
  have hrest : (0:ℝ) ≤ ((Nat.clog 2 n : ℝ)+1) * logs n (limit V) * (2 * (r:ℝ))^3 +
      8 * logs (n+1) (limit V) * ((r:ℝ))^3 +
      143 * (logs (n+1) (limit V) : ℝ)^2 * ((r:ℝ))^3 := by positivity
  unfold rowRate
  rw [show (3:ℝ) = ((3:ℕ):ℝ) from rfl]
  simp only [Real.rpow_natCast]
  linarith

/-- The words of the stored strips at one residue with paths cost at most a
quarter of the row rate over the host at any rate above its cube rate. -/
theorem conversionBudget_le (b : ℕ) (o : Order V) (ks : List (Weights V)) (r : ℕ) (hr : 1 ≤ r)
    (g : ℝ) (hg : ((Bits.perCube b (entryBits V r) : ℕ) : ℝ) ≤ g) :
    ((conversionBudget b o ks r : ℕ) : ℝ) ≤
      (rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) * g / 4 := by
  have hg0 : (0:ℝ) ≤ g := (Nat.cast_nonneg _).trans hg
  have hA0 : (0:ℝ) ≤ rowRate V (Fintype.card V) r 3 * (Fintype.card V : ℝ) * (depth o : ℝ) := by
    unfold rowRate
    positivity
  unfold conversionBudget
  split
  · rw [Nat.cast_zero]
    exact div_nonneg (mul_nonneg hA0 hg0) (by norm_num)
  · next hk =>
    have he : o.vertices.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup o.nodup, o.covers, card_univ]
    rw [he]
    have h1 := cubeRow_le b (Fintype.card V * depth o) r hr g hg
    have h1' : ((Bits.perCube b (entryBits V r) * (r * Fintype.card V * depth o) : ℕ) : ℝ) ≤
        rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o * g / 4 := by
      push_cast at h1 ⊢
      nlinarith
    exact h1'

/-- The columns of the shared reduction of the stored strips of the host to
the words of the primes of a list: per stored entry the cheaper of one
remainder tree over the whole list and the direct reduction at every prime. -/
def sharedColumns (b k : ℕ) (ps : List ℕ) (o : Order V) (N : V → List V) : ℕ :=
  sharedColumnsOf b k ps N (depth o) o.vertices

/-- The shared reduction of the stored strips of the host, at rank bound `r`,
is at most `r` times the vertices times the depth times the cheaper cube, for
at most `T` primes. -/
theorem sharedColumns_cube_le (ps : List ℕ) (o : Order V) (N : V → List V) (b k T : ℕ)
    (h : ∀ q ∈ ps, 0 < q) (hp : ∀ q ∈ ps, q ≤ 2^b) (hlt : ps.length ≤ T) (r : ℕ)
    (hb : bounded (host N) r (depth o) o.vertices) (hk : entryBits V r ≤ k) :
    sharedColumns b k ps o N ≤ (r * Fintype.card V * depth o) * sharedCube b k T := by
  have he : o.vertices.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup o.nodup, o.covers, card_univ]
  have hc := sharedColumnsOf_le b k ps N T h hp hlt r hk (depth o) o.vertices hb
  rw [he] at hc
  simpa only [sharedColumns] using hc

/-- The shared reduction of the stored strips of the host is at most half the
row rate over the host at rate `g` whenever twice the rank bound times the
cheaper cube is within the row rate at that rate; in particular whenever
twice the rank bound times the columns of the remainder tree is. -/
theorem sharedColumns_le (ps : List ℕ) (o : Order V) (N : V → List V) (b k T : ℕ)
    (h : ∀ q ∈ ps, 0 < q) (hp : ∀ q ∈ ps, q ≤ 2^b) (hlt : ps.length ≤ T) (r : ℕ)
    (hb : bounded (host N) r (depth o) o.vertices) (hk : entryBits V r ≤ k) (g : ℝ)
    (hσ : ((2 * r * sharedCube b k T : ℕ) : ℝ) ≤ (rowRate V (Fintype.card V) r 3 : ℝ) * g) :
    ((sharedColumns b k ps o N : ℕ) : ℝ) ≤
      (rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) * g / 2 := by
  have hrσ : ((r:ℝ)) * ((sharedCube b k T : ℕ) : ℝ) ≤ (rowRate V (Fintype.card V) r 3 : ℝ) * g / 2 := by
    rw [div_eq_mul_inv]
    push_cast at hσ
    nlinarith
  have h1 : ((sharedColumns b k ps o N : ℕ) : ℝ) ≤
      ((r * Fintype.card V * depth o * sharedCube b k T : ℕ) : ℝ) :=
    Nat.cast_le.mpr (sharedColumns_cube_le ps o N b k T h hp hlt r hb hk)
  push_cast at h1
  calc ((sharedColumns b k ps o N : ℕ) : ℝ)
      ≤ ((r:ℝ)) * ((Fintype.card V : ℕ) : ℝ) * ((depth o : ℕ) : ℝ) *
          ((sharedCube b k T : ℕ) : ℝ) := by nlinarith
    _ = ((r:ℝ) * ((sharedCube b k T : ℕ) : ℝ)) * ((Fintype.card V : ℕ) : ℝ) * ((depth o : ℕ) : ℝ) := by
        ring
    _ ≤ ((rowRate V (Fintype.card V) r 3 : ℝ) * g / 2) * ((Fintype.card V : ℕ) : ℝ) *
          ((depth o : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hrσ (by positivity)) (by positivity)
    _ = (rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) * g / 2 := by
        rw [div_eq_mul_inv]
        ring

/-- The shared reduction of the stored strips of the host, by the direct
reduction at most one cube of the word rate per stored entry and per prime of
the list, is at most a quarter of the row rate over the host for every prime
of the list, at any rate `g` above the cube rate at the magnitude of the
stored entries. -/
theorem sharedColumns_direct_le (ps : List ℕ) (o : Order V) (N : V → List V) (b T : ℕ)
    (h : ∀ q ∈ ps, 0 < q) (hp : ∀ q ∈ ps, q ≤ 2^b) (hlt : ps.length ≤ T) (r : ℕ)
    (hr : 1 ≤ r) (hb : bounded (host N) r (depth o) o.vertices) (g : ℝ)
    (hg : ((Bits.perCube b (entryBits V r) : ℕ) : ℝ) ≤ g) :
    ((sharedColumns b (entryBits V r) ps o N : ℕ) : ℝ) ≤
      (T : ℝ) * (rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o * g / 4) := by
  have he : o.vertices.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup o.nodup, o.covers, card_univ]
  have hc := sharedColumnsOf_le_cube b (entryBits V r) ps N T h hp hlt r le_rfl (depth o) o.vertices hb
  rw [he] at hc
  have hc' : ((sharedColumns b (entryBits V r) ps o N : ℕ) : ℝ) ≤
      ((r * (Fintype.card V * depth o) * (T * Bits.perCube b (entryBits V r)) : ℕ) : ℝ) := by
    have hc0 : ((sharedColumnsOf b (entryBits V r) ps N (depth o) o.vertices : ℕ) : ℝ) ≤
        ((r * (Fintype.card V * depth o) * (T * Bits.perCube b (entryBits V r)) : ℕ) : ℝ) := by
      have h1 : ((sharedColumnsOf b (entryBits V r) ps N (depth o) o.vertices : ℕ) : ℝ) ≤
          ((r * Fintype.card V * depth o * (T * Bits.perCube b (entryBits V r)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hc
      push_cast at h1 ⊢
      nlinarith
    exact hc0
  have hrow := cubeRow_le b (Fintype.card V * depth o) r hr g hg
  have hT : (0:ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
  have h3 : ((T : ℝ)) * ((r * (Fintype.card V * depth o) * Bits.perCube b (entryBits V r) : ℕ) : ℝ) ≤
      (T : ℝ) * (rowRate V (Fintype.card V) r 3 * ((Fintype.card V * depth o : ℕ)) * g / 4) :=
    mul_le_mul_of_nonneg_left hrow hT
  push_cast at hc' h3
  nlinarith

/-- The columns of the signed run on words of `b` bits: the plan of the host
once, the shared reduction of its stored strips to the words of the primes of
the list once, on words of `b` bits for entries of the magnitude of the rank
bound, and the words of every residue of the list. -/
def runColumns (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (r R : ℕ)
    (ps : List ℕ) (u v : V → ℤ) : ℕ :=
  planColumnsOf o N + sharedColumns b (entryBits V r) ps o N +
    (ps.map (fun p => residueColumns b o N ks r R p u v)).sum

/-- The signed run stays within the plan once, the shared reduction once and
the number of primes times the residue budget. -/
theorem runColumns_le (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (u v : V → ℤ) (R r T : ℕ) (hR : 1 ≤ R)
    (h : bounded (host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) (ps : List ℕ) (hps : ps.length ≤ T) :
    ((runColumns b o N ks r R ps u v : ℕ) : ℝ) ≤
      (planColumnsOf o N : ℝ) + (sharedColumns b (entryBits V r) ps o N : ℝ) +
        (T : ℝ) * residueBudget b o N ks r R := by
  unfold runColumns
  rw [Nat.cast_add, Nat.cast_add]
  refine add_le_add (add_le_add le_rfl le_rfl) ?_
  exact (residueColumns_sum_le b o N ks u v r R hR h hf ps).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hps) (residueBudget_nonneg b o N ks r R))

theorem primeCountBound_pos (n W h : ℕ) : 1 ≤ primeCountBound n W h := by
  unfold primeCountBound
  omega

theorem primeCountBound_two (n W h : ℕ) : 2 ≤ primeCountBound n W h := by
  unfold primeCountBound
  omega

/-- The run pays the plan within the first line at rate `g`, the shared
reduction within the fraction `c` of the row rate at rate `g`, and every
residue within a quarter of the row rate plus the path and traversal part at
rate `g`; the abstract budget pays the whole first line at every residue, so
for at least two residues the run stays within their number times the budget
whenever `c` is at most three quarters of their number minus one. -/
private theorem run_algebra {run plan sh res A P Q S T g c : ℝ}
    (hrun : run ≤ plan + sh + T * res) (hplan : plan ≤ A * g) (hsh : sh ≤ c * (Q * g))
    (hres : res ≤ Q * g / 4 + S * g) (hA : A = P + Q) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hg : 0 ≤ g)
    (hT : 2 ≤ T) (hc : c ≤ (3:ℝ)/4 * T - 1) : run ≤ T * (A + S) * g := by
  have h1 : run ≤ A * g + c * (Q * g) + T * (Q * g / 4 + S * g) :=
    hrun.trans (add_le_add (add_le_add hplan hsh)
      (mul_le_mul_of_nonneg_left hres (by linarith)))
  have h2 : A * g + c * (Q * g) + T * (Q * g / 4 + S * g) = (A + (c + T / 4) * Q + T * S) * g := by
    ring
  have h3 : A + (c + T / 4) * Q + T * S ≤ T * (A + S) := by
    rw [hA]
    have e1 : (0:ℝ) ≤ (T - 1) * P := mul_nonneg (by linarith) hP
    have e2 : (0:ℝ) ≤ ((3:ℝ)/4 * T - 1 - c) * Q := mul_nonneg (by linarith) hQ
    nlinarith
  exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right h3 hg)

/-- The plan and the residues of the run, at rate `g` above the word rate of
the plan and the cube rate at the magnitude of the stored entries: the plan
within the first line, every residue within a quarter of the row rate plus a
remainder `S`, and the budget as the first line plus `S`. -/
private theorem run_parts (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (R r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices)
    (g : ℝ) (hg : Bits.gramRate (Bits.planWidth (Fintype.card V + 1)) (limit V) ≤ g)
    (hc : Bits.perCube b (entryBits V r) ≤ g) :
    ∃ S, (0:ℝ) ≤ S ∧
      (planColumnsOf o N : ℝ) ≤
        (probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
          rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) * g ∧
      residueBudget b o N ks r R ≤
        (rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) * g / 4 + S * g ∧
      budget o N ks r R 3 =
        (probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
          rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) + S := by
  have hop : ((opColumns b : ℕ) : ℝ) ≤ g := (Nat.cast_le.mpr (perCube_le_opColumns b _)).trans hc
  have hP : ((Bits.perCube b (entryBits V r) : ℕ) : ℝ) ≤ g := hc
  have hX : (0:ℝ) ≤ ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) *
      ((∑ i, (N i).length : ℕ) : ℝ) := by positivity
  have hp : ((probeColumns N r : ℕ) : ℝ) + ((lookupColumns N r : ℕ) : ℝ) ≤
      ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) * ((∑ i, (N i).length : ℕ) : ℝ) * g := by
    rw [← Nat.cast_add]
    exact (probesColumns_le_plan N r).trans (mul_le_mul_of_nonneg_left hg hX)
  have hA : 0 ≤ (r:ℝ) * ((∑ i, (N i).length : ℕ) : ℝ) +
      rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o := by
    unfold rowRate
    positivity
  have h2 : ((r:ℝ) * ((∑ i, (N i).length : ℕ) : ℝ) +
        rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) *
        (Bits.gramRate (Bits.planWidth (Fintype.card V + 1)) (limit V) : ℝ) ≤
      ((r:ℝ) * ((∑ i, (N i).length : ℕ) : ℝ) +
        rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) * g :=
    mul_le_mul_of_nonneg_left hg hA
  have hplan : (planColumnsOf o N : ℝ) ≤
      (probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
        rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) * g := by
    refine (planColumnsOf_le o N r hr h).trans ?_
    unfold planColumns
    refine (add_le_add hp h2).trans_eq ?_
    rw [← add_mul]
    unfold probeRate
    ring
  have hX : 0 ≤ ((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) +
      (o.vertices.length : ℝ) *
        ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ) := by
    positivity
  have hpt : (((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) *
      (opColumns b : ℝ) +
      (o.vertices.length : ℝ) *
        ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ) *
        (opColumns b : ℝ)) ≤
      (((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) +
      (o.vertices.length : ℝ) *
          ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ)) *
        g := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left hop hX
  have hb : budget o N ks r R 3 =
      (probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
        rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) +
      (((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) +
      (o.vertices.length : ℝ) *
          ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ)) := by
    rw [budget, traversalRate_three]
    push_cast
    ring
  have hconv := conversionBudget_le b o ks r hr g hP
  have hres : residueBudget b o N ks r R ≤
      (rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) * g / 4 +
        (((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) +
        (o.vertices.length : ℝ) *
          ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ)) * g := by
    unfold residueBudget
    simpa only [add_assoc] using add_le_add hconv hpt
  exact ⟨_, hX, hplan, hres, hb⟩

/-- The signed run, the plan once, the shared reduction once and the residues
of at most `T ≥ 2` primes, stays within `T` times the abstract budget at the
schoolbook exponent times any rate `g` above the word rate of the plan and
the residue cube rate at the magnitude of the stored entries: the shared
reduction takes the cheaper route, and the direct reduction is one cube of
the word rate per stored entry and per prime. -/
theorem runColumns_le_budget (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (u v : V → ℤ) (R r T : ℕ) (hr : 1 ≤ r) (hR : 1 ≤ R) (hT : 2 ≤ T)
    (h : bounded (host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) (ps : List ℕ)
    (hpos : ∀ q ∈ ps, 0 < q) (hfit : ∀ q ∈ ps, q ≤ 2^b) (hps : ps.length ≤ T)
    (g : ℝ) (hg : Bits.gramRate (Bits.planWidth (Fintype.card V + 1)) (limit V) ≤ g)
    (hc : Bits.perCube b (entryBits V r) ≤ g) :
    ((runColumns b o N ks r R ps u v : ℕ) : ℝ) ≤ (T : ℝ) * budget o N ks r R 3 * g := by
  have hr1 := runColumns_le b o N ks u v R r T hR h hf ps hps
  obtain ⟨S, hS, hplan, hres, hb⟩ := run_parts b o N ks R r hr h g hg hc
  have hsh := sharedColumns_direct_le ps o N b T hpos hfit hps r hr h g hc
  have hg0 : (0:ℝ) ≤ g := (Nat.cast_nonneg _).trans hc
  have hP0 : (0:ℝ) ≤ probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) := by
    unfold probeRate
    positivity
  have hQ0 : (0:ℝ) ≤ rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o := by
    unfold rowRate
    positivity
  have hT' : (2:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT
  have hc' : ((T:ℝ)/4) ≤ (3:ℝ)/4 * T - 1 := by linarith
  have e : (T:ℝ) * (rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o * g / 4) =
      ((T:ℝ)/4) * ((rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) * g) := by ring
  rw [e] at hsh
  rw [hb]
  exact run_algebra hr1 hplan hsh hres rfl hP0 hQ0 hg0 hT' hc'

/-- The signed run with the shared reduction by the remainder tree alone,
within `T` times the abstract budget at the schoolbook exponent times any
rate `g` above the word rate of the plan, the residue cube rate at the
magnitude of the stored entries, and twice the rank bound times the columns
`treeCube` of one shared remainder tree over the row rate. -/
theorem runColumns_le_budget_tree (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (u v : V → ℤ) (R r T : ℕ) (hr : 1 ≤ r) (hR : 1 ≤ R) (hT : 2 ≤ T)
    (h : bounded (host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) (ps : List ℕ)
    (hpos : ∀ q ∈ ps, 0 < q) (hfit : ∀ q ∈ ps, q ≤ 2^b) (hps : ps.length ≤ T)
    (g : ℝ) (hg : Bits.gramRate (Bits.planWidth (Fintype.card V + 1)) (limit V) ≤ g)
    (hc : Bits.perCube b (entryBits V r) ≤ g)
    (hσ : ((2 * r * treeCube b (entryBits V r) T : ℕ) : ℝ) ≤
      (rowRate V (Fintype.card V) r 3 : ℝ) * g) :
    ((runColumns b o N ks r R ps u v : ℕ) : ℝ) ≤ (T : ℝ) * budget o N ks r R 3 * g := by
  have hr1 := runColumns_le b o N ks u v R r T hR h hf ps hps
  obtain ⟨S, hS, hplan, hres, hb⟩ := run_parts b o N ks R r hr h g hg hc
  have hσ' : ((2 * r * sharedCube b (entryBits V r) T : ℕ) : ℝ) ≤
      (rowRate V (Fintype.card V) r 3 : ℝ) * g :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (sharedCube_le_tree _ _ _))).trans hσ
  have hsh := sharedColumns_le ps o N b (entryBits V r) T hpos hfit hps r h le_rfl g hσ'
  have hg0 : (0:ℝ) ≤ g := (Nat.cast_nonneg _).trans hc
  have hP0 : (0:ℝ) ≤ probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) := by
    unfold probeRate
    positivity
  have hQ0 : (0:ℝ) ≤ rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o := by
    unfold rowRate
    positivity
  have hT' : (2:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT
  have hc' : ((1:ℝ)/2) ≤ (3:ℝ)/4 * T - 1 := by linarith
  have e : ((1:ℝ)/2) * ((rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) * g) =
      (rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) * g / 2 := by ring
  rw [← e] at hsh
  rw [hb]
  exact run_algebra hr1 hplan hsh hres rfl hP0 hQ0 hg0 hT' hc'

/-- The same exact signed total as `signed_schedule`, now priced in residue
words with the plan and the shared reduction charged once: the plan, the
shared reduction and every residue stay within the plan, the shared
reduction and the prime count bound times the residue budget. -/
theorem signed_schedule_words (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (u v : V → ℤ) (W r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices)
    (hu : ∀ i, |u i| ≤ (W:ℤ)) (hv : ∀ i, |v i| ≤ (W:ℤ))
    (hz : ∀ ws ∈ ks, ∀ z ∈ ws, ∀ i, |z i| ≤ (W:ℤ)) :
    let R := width (depth o) r (internal ks)
    exactRun o N R W ks u v = total N ks u v ∧
    ((runColumns b o N ks r R (chosen o N ks W) u v : ℕ) : ℝ) ≤
      (planColumnsOf o N : ℝ) + (sharedColumns b (entryBits V r) (chosen o N ks W) o N : ℝ) +
        primeCountBound (Fintype.card V) W (roles ks) * residueBudget b o N ks r R := by
  refine ⟨exactRun_eq _ _ _ _ _ _ _ hu hv hz, ?_⟩
  let R := width (depth o) r (internal ks)
  have hR : 1 ≤ R := hr.trans (Nat.le_add_right _ _)
  have hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R := fun ws hw =>
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (len_le ks ws hw)) _
  exact runColumns_le b o N ks u v R r _ hR h hf _ (chosen_le _ _ _ _)

/-- The signed run over primes of at most `b` bits stays within the prime
count bound times the abstract budget at the schoolbook exponent times the
larger of two rates: the word rate of the plan and the residue cube rate at
the magnitude of the stored entries. -/
theorem signed_schedule_words_budget (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (u v : V → ℤ) (W r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices)
    (hfit : ∀ q ∈ chosen o N ks W, q ≤ 2^b) :
    let R := width (depth o) r (internal ks)
    ((runColumns b o N ks r R (chosen o N ks W) u v : ℕ) : ℝ) ≤
      (primeCountBound (Fintype.card V) W (roles ks) : ℝ) * budget o N ks r R 3 *
        max (Bits.gramRate (Bits.planWidth (Fintype.card V + 1)) (limit V) : ℝ)
          ((Bits.perCube b (entryBits V r) : ℕ) : ℝ) := by
  let R := width (depth o) r (internal ks)
  let T := primeCountBound (Fintype.card V) W (roles ks)
  have hR : 1 ≤ R := hr.trans (Nat.le_add_right _ _)
  have hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R := fun ws hw =>
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (len_le ks ws hw)) _
  have hch : ∀ q ∈ chosen o N ks W, q.Prime := by
    intro q hq
    unfold chosen at hq
    exact Bits.moduli_prime _ _ q hq
  exact runColumns_le_budget b o N ks u v R r T hr hR (primeCountBound_two _ _ _) h hf _
    (fun q hq => (hch q hq).pos) hfit (chosen_le _ _ _ _) _ (le_max_left _ _) (le_max_right _ _)

/-- The signed run over primes of at most `b` bits with the shared reduction
by the remainder tree alone, within the prime count bound times the abstract
budget at the schoolbook exponent times the largest of three rates: the word
rate of the plan, the residue cube rate at the magnitude of the stored
entries, and twice the rank bound times `treeCube` over the row rate: the
rate at which the tree fits in half the row rate. -/
theorem signed_schedule_words_budget_tree (b : ℕ) (o : Order V) (N : V → List V)
    (ks : List (Weights V)) (u v : V → ℤ) (W r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices)
    (hfit : ∀ q ∈ chosen o N ks W, q ≤ 2^b) :
    let R := width (depth o) r (internal ks)
    let T := primeCountBound (Fintype.card V) W (roles ks)
    ((runColumns b o N ks r R (chosen o N ks W) u v : ℕ) : ℝ) ≤
      (T : ℝ) * budget o N ks r R 3 *
        max (Bits.gramRate (Bits.planWidth (Fintype.card V + 1)) (limit V) : ℝ)
          (max ((Bits.perCube b (entryBits V r) : ℕ) : ℝ)
            (((2 * r * treeCube b (entryBits V r) T : ℕ) : ℝ) /
              (rowRate V (Fintype.card V) r 3 : ℝ))) := by
  let R := width (depth o) r (internal ks)
  let T := primeCountBound (Fintype.card V) W (roles ks)
  have hR : 1 ≤ R := hr.trans (Nat.le_add_right _ _)
  have hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R := fun ws hw =>
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (len_le ks ws hw)) _
  have hpos : rowRate V (Fintype.card V) r 3 > 0 := rowRate_pos _ _ _ hr
  have hσ : ((2 * r * treeCube b (entryBits V r) T : ℕ) : ℝ) ≤
      (rowRate V (Fintype.card V) r 3 : ℝ) *
        max (Bits.gramRate (Bits.planWidth (Fintype.card V + 1)) (limit V) : ℝ)
          (max ((Bits.perCube b (entryBits V r) : ℕ) : ℝ)
            (((2 * r * treeCube b (entryBits V r) T : ℕ) : ℝ) /
              (rowRate V (Fintype.card V) r 3 : ℝ))) := by
    have e : (rowRate V (Fintype.card V) r 3 : ℝ) *
        ((((2 * r * treeCube b (entryBits V r) T : ℕ) : ℝ) /
          (rowRate V (Fintype.card V) r 3 : ℝ))) =
        ((2 * r * treeCube b (entryBits V r) T : ℕ) : ℝ) := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ hpos.ne'
    have h1 : ((2 * r * treeCube b (entryBits V r) T : ℕ) : ℝ) ≤
        (rowRate V (Fintype.card V) r 3 : ℝ) *
          ((((2 * r * treeCube b (entryBits V r) T : ℕ) : ℝ) /
            (rowRate V (Fintype.card V) r 3 : ℝ))) := e.symm.le
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hpos.le)
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hch : ∀ q ∈ chosen o N ks W, q.Prime := by
    intro q hq
    unfold chosen at hq
    exact Bits.moduli_prime _ _ q hq
  exact runColumns_le_budget_tree b o N ks u v R r T hr hR (primeCountBound_two _ _ _) h hf _
    (fun q hq => (hch q hq).pos) hfit (chosen_le _ _ _ _) _ (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) hσ

end DyadicRank.Hier
