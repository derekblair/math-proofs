import MathProofs.DyadicRank.WordProjection
import MathProofs.DyadicRank.LeafTally

/-! The per-residue bound of Budget in residue words. One residue at a prime
costs the sparse plan of the host in words (the eliminations of WordPlan and
the tile products of WordProjection at every cut in both orientations), then
the path construction and the tallied traversal of LeafTally at the column
price of one ring operation. The bound `wordBudget` replaces the first line of
the abstract budget by its value at the schoolbook exponent times the word
rate of WordBasis, and the other two lines by their ring-operation counts
times the column price. It is at most the abstract budget at the schoolbook
exponent times the larger of the two word rates. The exact signed total over
all selected primes is unchanged. -/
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

/-- The per-residue bound in residue words. The sparse plan is charged at the
word rate of WordBasis, the path construction and the traversal at the column
price of one ring operation on words of `b` bits. -/
def wordBudget (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (r R : ℕ) : ℝ :=
  (probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
    rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o) *
    (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) +
  (((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) * (opColumns b : ℝ) +
    (o.vertices.length : ℝ) *
      ((ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3) : ℕ) : ℝ) *
      (opColumns b : ℝ))

theorem wordBudget_nonneg (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (r R : ℕ) :
    0 ≤ wordBudget b o N ks r R := by
  unfold wordBudget probeRate rowRate
  positivity

/-- The word budget is at most the abstract budget at the schoolbook exponent
times the larger of the two word rates. -/
theorem wordBudget_le (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (r R : ℕ) :
    wordBudget b o N ks r R ≤
      budget o N ks r R 3 * max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) := by
  have hg : Bits.gramRate (Fintype.card V + 1) (limit V) ≤
      max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) := le_max_left _ _
  have hc : opColumns b ≤ max (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) (opColumns b) :=
    le_max_right _ _
  have hA : 0 ≤ probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
      rowRate V (Fintype.card V) r 3 * Fintype.card V * depth o := by
    unfold probeRate rowRate
    positivity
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
  unfold wordBudget budget
  rw [traversalRate_three]
  exact (add_le_add (mul_le_mul_of_nonneg_left hg hA) h2).trans_eq (by ring)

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

/-- The columns of one residue at a prime `p` on words of `b` bits: the sparse
plan of the host in words, then the path construction and the tallied
traversal at the column price. A composite modulus costs nothing. -/
def residueColumns (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (R p : ℕ)
    (u v : V → ℤ) : ℕ :=
  if h : p.Prime then
    have : Fact p.Prime := ⟨h⟩
    let a := buildOver (ZMod p) N (depth o) o.vertices
    pricesWords N (depth o) o.vertices +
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

/-- Every residue at a prime on words of `b` bits stays within the word budget. -/
theorem residueColumns_le (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V)) (R p : ℕ)
    (u v : V → ℤ) (r : ℕ) (hr : 1 ≤ r) (hR : 1 ≤ R)
    (h : bounded (host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) :
    ((residueColumns b o N ks R p u v : ℕ) : ℝ) ≤ wordBudget b o N ks r R := by
  unfold residueColumns
  split
  · next hp =>
    have : Fact p.Prime := ⟨hp⟩
    have hg : (0 : ℝ) ≤ (Bits.gramRate (Fintype.card V + 1) (limit V) : ℝ) :=
      Nat.cast_nonneg _
    have hplan := (pricesWords_le N (depth o) o.vertices).trans
      (mul_le_mul_of_nonneg_right (totalPrice N o r 3 (by norm_num) hr h) hg)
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
    rw [Nat.cast_add]
    refine add_le_add hplan ?_
    refine (Nat.cast_le.mpr hs).trans_eq ?_
    push_cast
    ring
  · rw [Nat.cast_zero]
    exact wordBudget_nonneg b o N ks r R

/-- The same exact signed total as `signed_schedule`, now priced in residue
words: every residue stays within the word budget. -/
theorem signed_schedule_words (b : ℕ) (o : Order V) (N : V → List V) (ks : List (Weights V))
    (u v : V → ℤ) (W r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices)
    (hu : ∀ i, |u i| ≤ (W:ℤ)) (hv : ∀ i, |v i| ≤ (W:ℤ))
    (hz : ∀ ws ∈ ks, ∀ z ∈ ws, ∀ i, |z i| ≤ (W:ℤ)) :
    let R := width (depth o) r (internal ks)
    exactRun o N R W ks u v = total N ks u v ∧
    ((chosen o N ks W).map (fun p => residueColumns b o N ks R p u v)).sum ≤
      primeCountBound (Fintype.card V) W (roles ks) * wordBudget b o N ks r R := by
  refine ⟨exactRun_eq _ _ _ _ _ _ _ hu hv hz, ?_⟩
  let R := width (depth o) r (internal ks)
  have hR : 1 ≤ R := hr.trans (Nat.le_add_right _ _)
  have hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R := fun ws hw =>
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (len_le ks ws hw)) _
  have he (ps : List ℕ) : ((ps.map (fun p => residueColumns b o N ks R p u v)).sum : ℝ) ≤
      (ps.length : ℝ) * wordBudget b o N ks r R := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have h1 : (((p :: ps).map (fun q => residueColumns b o N ks R q u v)).sum : ℝ) =
          ((residueColumns b o N ks R p u v : ℕ) : ℝ) +
            ((ps.map (fun q => residueColumns b o N ks R q u v)).sum : ℝ) := by
        rw [List.map_cons, List.sum_cons, Nat.cast_add]
      calc ((p :: ps).map (fun q => residueColumns b o N ks R q u v)).sum
          = ((residueColumns b o N ks R p u v : ℕ) : ℝ) +
              ((ps.map (fun q => residueColumns b o N ks R q u v)).sum : ℝ) := h1
        _ ≤ wordBudget b o N ks r R + (ps.length : ℝ) * wordBudget b o N ks r R :=
          add_le_add (residueColumns_le b o N ks R p u v r hr hR h hf) ih
        _ = ((p :: ps).length : ℝ) * wordBudget b o N ks r R := by
          rw [List.length_cons, Nat.cast_succ, add_mul]
          ring
  exact (he _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (chosen_le _ _ _ _))
      (wordBudget_nonneg b o N ks r R))

end DyadicRank.Hier
