import MathProofs.DyadicRank.WordBasis

/-! Run the word eliminations on the actual batches chosen bottom up.
The cost here excludes construction of the Gram matrices, their support
probes and the moduli: it is bounded by the elimination charge of MergeTree
without the probes. -/
noncomputable section
namespace DyadicRank.Bits
open Sparse Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def wordMerge (W : ℕ) (a : I → I → ℤ) (s : Finset I) :=
  let u := trials (wordWidth (Fintype.card I) W) (Nat.clog 2 (W+1))
    (Matrix.of fun i j : s => a i.val j.val) (moduli 1 (Gram.cap s.card W))
  (u.1.image Subtype.val, u.2)

def wordTree (W : ℕ) (a : I → I → ℤ) : ℕ → List I → Finset I × ℕ
  | 0, vs => wordMerge W a vs.toFinset
  | d+1, vs =>
    let l := wordTree W a d (left vs)
    let r := wordTree W a d (right vs)
    let t := wordMerge W a (l.1 ∪ r.1)
    (t.1, t.2 + (l.2 + r.2))

/-- One merge costs at most its elimination charge times the word rate. -/
theorem merge_elim (R : I → Finset J) (s : Finset I) :
    (wordMerge (limit J) (overlap R) s).1 = keep R s ∧
    ((wordMerge (limit J) (overlap R) s).2 : ℝ) ≤
      elim J 3 s * gramRate (Fintype.card I) (limit J) := by
  obtain ⟨he,hc⟩ := gramTrials_spec R s
  refine ⟨he, ?_⟩
  show ((gramTrials R s).2 : ℝ) ≤ elim J 3 s * gramRate (Fintype.card I) (limit J)
  rw [elim, show (3:ℝ) = ((3:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact (Nat.cast_le (α := ℝ) |>.mpr hc).trans_eq (by push_cast; ring)

theorem merge_price (R : I → Finset J) (s : Finset I) :
    (wordMerge (limit J) (overlap R) s).1 = keep R s ∧
    ((wordMerge (limit J) (overlap R) s).2 : ℝ) ≤ Sparse.charge R 3 s * gramRate (Fintype.card I) (limit J) := by
  obtain ⟨he, hc⟩ := merge_elim R s
  refine ⟨he, hc.trans ?_⟩
  rw [charge_eq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)

/-- The eliminations of a tree cost at most the elimination charge of its
batches times the word rate. -/
theorem tree_elim_price (R : I → Finset J) (d : ℕ) (vs : List I) :
    (wordTree (limit J) (overlap R) d vs).1 = (tree R d vs).ids ∧
    ((wordTree (limit J) (overlap R) d vs).2 : ℝ) ≤
      elimBill J 3 (tree R d vs) * gramRate (Fintype.card I) (limit J) := by
  induction d generalizing vs with
  | zero =>
    obtain ⟨he, hc⟩ := merge_elim R vs.toFinset
    exact ⟨by simpa [wordTree, tree] using he, by simpa [wordTree, tree, elimBill] using hc⟩
  | succ d ih =>
    obtain ⟨ha,hb⟩ := ih (left vs)
    obtain ⟨hc,hd⟩ := ih (right vs)
    obtain ⟨he,hf⟩ := merge_elim R ((tree R d (left vs)).ids ∪ (tree R d (right vs)).ids)
    simp only [wordTree, ha, hc, tree, he, true_and, elimBill, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append, Nat.cast_add, add_mul]
    exact add_le_add hf (add_le_add hb hd)

theorem tree_price (R : I → Finset J) (d : ℕ) (vs : List I) :
    (wordTree (limit J) (overlap R) d vs).1 = (tree R d vs).ids ∧
    ((wordTree (limit J) (overlap R) d vs).2 : ℝ) ≤ bill R 3 (tree R d vs) * gramRate (Fintype.card I) (limit J) := by
  obtain ⟨he, hc⟩ := tree_elim_price R d vs
  refine ⟨he, hc.trans ?_⟩
  rw [bill_eq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)

theorem word_basis (R : I → Finset J) (o : Order I) (r : ℕ)
    (hr : (data R).rank ≤ r) (hp : 1 ≤ r) :
    let t := wordTree (limit J) (overlap R) (depth o) o.vertices
    BasisFor R univ t.1 ∧ (t.2 : ℝ) ≤
      ((depth o : ℝ) + 1) * allowance R o.vertices.length r 3 univ *
        gramRate (Fintype.card I) (limit J) := by
  obtain ⟨he,hc⟩ := tree_price R (depth o) o.vertices
  dsimp only
  rw [he, ← o.covers]
  refine ⟨tree_basis _ _ _, ?_⟩
  rw [o.covers]
  exact hc.trans (mul_le_mul_of_nonneg_right (plan_bound R o r 3 (by norm_num) hr hp)
    (by positivity))

end DyadicRank.Bits
