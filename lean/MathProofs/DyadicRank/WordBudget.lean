import MathProofs.DyadicRank.WordProbes
import MathProofs.DyadicRank.LeafTally

/-! The per-residue bound of Budget in residue words, with the plan of the
host charged once. The plan — the Gram entries of the plans of the host at
the column price of a count (WordProbes) and the plans in words without them
(WordPlan and WordProjection) — depends on the host alone, not on the
characteristic or on the weights, so the signed run pays it once
(`planColumnsOf`). One residue at a prime then costs the path construction
and the tallied traversal of LeafTally at the column price of one ring
operation on words of `b` bits (`residueColumns`), within `residueBudget`.
The bound `wordBudget` is the plan once plus one residue; it is at most the
abstract budget at the schoolbook exponent times the larger of the two word
rates, and the signed run, the plan once and every residue of the chosen
primes (`runColumns`), stays within the plan plus the prime count bound times
the residue budget. The exact signed total over all selected primes is
unchanged. -/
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

/-- The closed form of the first line: the probe columns and the probe-free
price of the plans of the host in words. It bounds the columns of the plan. -/
def planColumns (o : Order V) (N : V → List V) (r : ℕ) : ℝ :=
  (probeColumns N r : ℝ) +
    ((r:ℝ) * ((∑ i, (N i).length : ℕ) : ℝ) +
      rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) *
      (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ)

/-- The columns of the plan of the host: the Gram entries of the plans at the
column price of a count and the plans in words without them. The plan depends
on the host alone, not on the characteristic or on the weights, so a run of
several residues pays it once. -/
def planColumnsOf (o : Order V) (N : V → List V) : ℕ :=
  probesWords N (depth o) o.vertices * countColumns (limit V) +
    pricesWords N (depth o) o.vertices

set_option linter.unusedVariables false in
/-- The residue part of the word budget: the path construction and the
tallied traversal at the column price of one ring operation on words of `b`
bits. It takes the host for a uniform signature and does not depend on it. -/
def residueBudget (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (r R : ℕ) : ℝ :=
  ((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) * (opColumns b : ℝ) +
    (o.vertices.length : ℝ) *
      ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ) *
      (opColumns b : ℝ)

theorem residueBudget_nonneg (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (r R : ℕ) : 0 ≤ residueBudget b o N ks r R := by
  unfold residueBudget
  positivity

/-- The word budget: the plan of the host once and one residue. -/
def wordBudget (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (r R : ℕ) : ℝ :=
  (planColumnsOf o N : ℝ) + residueBudget b o N ks r R

theorem wordBudget_nonneg (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (r R : ℕ) :
    0 ≤ wordBudget b o N ks r R := by
  unfold wordBudget
  exact add_nonneg (Nat.cast_nonneg _) (residueBudget_nonneg b o N ks r R)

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

/-- The columns of one residue at a prime `p` on words of `b` bits: the path
construction and the tallied traversal at the column price. The plan of the
host is charged once by `planColumnsOf`. A composite modulus costs nothing. -/
def residueColumns (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (R p : ℕ)
    (u v : V → ℤ) : ℕ :=
  if h : p.Prime then
    have : Fact p.Prime := ⟨h⟩
    let a := buildOver (ZMod p) N (depth o) o.vertices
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
        (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) :=
  (pricesWords_le N (depth o) o.vertices).trans
    (mul_le_mul_of_nonneg_right (totalElimPrice N o r 3 (by norm_num) hr h)
      (by positivity))

/-- The plan of the host stays within the closed-form first line of the word
budget. -/
theorem planColumnsOf_le (o : Order V) (N : V → List V) (r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices) :
    ((planColumnsOf o N : ℕ) : ℝ) ≤ planColumns o N r := by
  have hprobes : ((probesWords N (depth o) o.vertices * countColumns (limit V) : ℕ) : ℝ) ≤
      (probeColumns N r : ℝ) :=
    Nat.cast_le.mpr (probesWords_columns N o r hr h)
  have hplan := pricesWords_line o N r hr h
  unfold planColumnsOf planColumns
  rw [Nat.cast_add]
  exact add_le_add hprobes hplan

/-- The word budget, the plan once and one residue, is at most the abstract
budget at the schoolbook exponent times the larger of the two word rates. -/
theorem wordBudget_le (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (r R : ℕ)
    (hr : 1 ≤ r) (h : bounded (host N) r (depth o) o.vertices) :
    wordBudget b o N ks r R ≤
      budget o N ks r R 3 * max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) := by
  have hg : Bits.gramRate (Fintype.card V + 1) (limit V) ≤
      max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) := le_max_left _ _
  have hc : opColumns b ≤ max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) :=
    le_max_right _ _
  have hX : (0:ℝ) ≤ ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) *
      ((∑ i, (N i).length : ℕ) : ℝ) := by positivity
  have hp : ((probeColumns N r : ℕ) : ℝ) ≤
      ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) * (2 * (r:ℝ)) * ((∑ i, (N i).length : ℕ) : ℝ) *
        max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) :=
    (probeColumns_le N r).trans (mul_le_mul_of_nonneg_left hg hX)
  have hplan : planColumns o N r ≤
      (probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
        rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) *
        max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) := by
    have hA : 0 ≤ (r:ℝ) * ((∑ i, (N i).length : ℕ) : ℝ) +
        rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o := by
      unfold rowRate
      positivity
    have h2 : ((r:ℝ) * ((∑ i, (N i).length : ℕ) : ℝ) +
          rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) *
          (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) ≤
        ((r:ℝ) * ((∑ i, (N i).length : ℕ) : ℝ) +
          rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) *
          max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) :=
      mul_le_mul_of_nonneg_left hg hA
    unfold planColumns
    refine (add_le_add hp h2).trans_eq ?_
    rw [← add_mul]
    unfold probeRate
    ring
  have hX : 0 ≤ ((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) +
      (o.vertices.length : ℝ) *
        ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ) := by
    positivity
  have h2 : (((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) *
      (opColumns b : ℝ) +
      (o.vertices.length : ℝ) *
        ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ) *
        (opColumns b : ℝ)) ≤
      (((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) +
      (o.vertices.length : ℝ) *
          ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ)) *
        max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left hc hX
  have hp' := planColumnsOf_le o N r hr h
  have hb : budget o N ks r R 3 =
      (probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
        rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) +
      (((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) +
        (o.vertices.length : ℝ) *
          ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ)) := by
    rw [budget, traversalRate_three]
    push_cast
    ring
  have hrw : ((probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
        rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) +
      (((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) +
        (o.vertices.length : ℝ) *
          ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ))) *
      max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) =
      (probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
        rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) *
        max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) +
      (((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) +
        (o.vertices.length : ℝ) *
          ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ)) *
        max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) := by ring
  rw [show wordBudget b o N ks r R = (planColumnsOf o N : ℝ) + residueBudget b o N ks r R from rfl, hb,
    hrw]
  exact add_le_add (hp'.trans hplan) h2

/-- Every residue at a prime on words of `b` bits stays within the residue
budget. -/
theorem residueColumns_le (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (R p : ℕ)
    (u v : V → ℤ) (r : ℕ) (hR : 1 ≤ R)
    (h : bounded (host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) :
    ((residueColumns b o N ks R p u v : ℕ) : ℝ) ≤ residueBudget b o N ks r R := by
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
    dsimp only
    exact hs2
  · rw [Nat.cast_zero]
    exact residueBudget_nonneg b o N ks r R

/-- The residues of a list of primes stay within their number times the
residue budget. -/
theorem residueColumns_sum_le (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (u v : V → ℤ) (R r : ℕ) (hR : 1 ≤ R)
    (h : bounded (host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) (ps : List ℕ) :
    ((ps.map (fun p => residueColumns b o N ks R p u v)).sum : ℝ) ≤
      (ps.length : ℝ) * residueBudget b o N ks r R := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_succ]
    exact (add_le_add (residueColumns_le b o N ks R p u v r hR h hf) ih).trans_eq (by ring)

/-- The columns of the signed run on words of `b` bits: the plan of the host
once and every residue of the list of primes. -/
def runColumns (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (R : ℕ)
    (ps : List ℕ) (u v : V → ℤ) : ℕ :=
  planColumnsOf o N + (ps.map (fun p => residueColumns b o N ks R p u v)).sum

/-- The signed run stays within the plan once and the number of primes times
the residue budget. -/
theorem runColumns_le (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (u v : V → ℤ) (R r T : ℕ) (hR : 1 ≤ R)
    (h : bounded (host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) (ps : List ℕ) (hps : ps.length ≤ T) :
    ((runColumns b o N ks R ps u v : ℕ) : ℝ) ≤
      (planColumnsOf o N : ℝ) + (T : ℝ) * residueBudget b o N ks r R := by
  unfold runColumns
  rw [Nat.cast_add]
  refine add_le_add le_rfl ?_
  exact (residueColumns_sum_le b o N ks u v R r hR h hf ps).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hps) (residueBudget_nonneg b o N ks r R))

theorem primeCountBound_pos (n W h : ℕ) : 1 ≤ primeCountBound n W h := by
  unfold primeCountBound
  omega

/-- The same exact signed total as `signed_schedule`, now priced in residue
words with the plan charged once: the plan and every residue stay within the
plan plus the prime count bound times the residue budget. -/
theorem signed_schedule_words (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (u v : V → ℤ) (W r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices)
    (hu : ∀ i, |u i| ≤ (W:ℤ)) (hv : ∀ i, |v i| ≤ (W:ℤ))
    (hz : ∀ ws ∈ ks, ∀ z ∈ ws, ∀ i, |z i| ≤ (W:ℤ)) :
    let R := width (depth o) r (internal ks)
    exactRun o N R W ks u v = total N ks u v ∧
    ((runColumns b o N ks R (chosen o N ks W) u v : ℕ) : ℝ) ≤
      (planColumnsOf o N : ℝ) +
        primeCountBound (Fintype.card V) W (roles ks) * residueBudget b o N ks r R := by
  refine ⟨exactRun_eq _ _ _ _ _ _ _ hu hv hz, ?_⟩
  let R := width (depth o) r (internal ks)
  have hR : 1 ≤ R := hr.trans (Nat.le_add_right _ _)
  have hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R := fun ws hw =>
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (len_le ks ws hw)) _
  exact runColumns_le b o N ks u v R r _ hR h hf _ (chosen_le _ _ _ _)

/-- The former shape of the bound: the signed run also stays within the prime
count bound times the word budget, the plan once plus one residue. -/
theorem signed_schedule_words_budget (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (u v : V → ℤ) (W r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices)
    (hu : ∀ i, |u i| ≤ (W:ℤ)) (hv : ∀ i, |v i| ≤ (W:ℤ))
    (hz : ∀ ws ∈ ks, ∀ z ∈ ws, ∀ i, |z i| ≤ (W:ℤ)) :
    let R := width (depth o) r (internal ks)
    ((runColumns b o N ks R (chosen o N ks W) u v : ℕ) : ℝ) ≤
      primeCountBound (Fintype.card V) W (roles ks) * wordBudget b o N ks r R := by
  let R := width (depth o) r (internal ks)
  have h1 := (signed_schedule_words b o N ks u v W r hr h hu hv hz).2
  have hT : (1 : ℝ) ≤ (primeCountBound (Fintype.card V) W (roles ks) : ℝ) :=
    Nat.one_le_cast.mpr (primeCountBound_pos _ _ _)
  have hnn : (0:ℝ) ≤ (planColumnsOf o N : ℝ) := Nat.cast_nonneg _
  have hrn : (0:ℝ) ≤ residueBudget b o N ks r R := residueBudget_nonneg b o N ks r R
  dsimp only [R] at h1 hT ⊢
  unfold wordBudget
  refine h1.trans ?_
  have : (1:ℝ) * (planColumnsOf o N : ℝ) ≤ (primeCountBound (Fintype.card V) W (roles ks) : ℝ) *
      (planColumnsOf o N : ℝ) := by nlinarith
  nlinarith

end DyadicRank.Hier
