import MathProofs.DyadicRank.StoredCount
import MathProofs.DyadicRank.MomentCost
import MathProofs.DyadicRank.Routing

/-! A common bound on the contraction and path construction schedules
using the actual stored dimensions, with the same padded square price
as in the sparse plan. The algebra price is not a bit model. -/
noncomputable section
namespace DyadicRank.Hier
variable {V I K : Type}

/-- With zero or one path the first group is empty. Accumulate each
weighted column on both shores and pair the results, allowing ten
scalar operations per vertex and coordinate including the final dot. -/
def splitPrice (R S : ℕ) (w : ℝ) (a : Rect V K) : ℝ :=
  if a.length < 2 then 10*S*(R:ℝ)^a.length else rectCost R S w a

def traversal (R : ℕ) (w : ℝ) (ks : List I) :
    (d : ℕ) → List V → (I → Store V K d) → ℝ
  | 0, vs, _ => (ks.length+3:ℝ)*vs.length*vs.length
  | d+1, vs, a =>
    traversal R w ks d (left vs) (fun i => (a i).ll) +
    traversal R w ks d (right vs) (fun i => (a i).rr) +
    splitPrice R vs.length w (ks.map fun i => (a i).lr) +
    splitPrice R vs.length w (ks.map fun i => (a i).rl) + 3*vs.length

def traversalRate (d p R : ℕ) (w : ℝ) : ℝ :=
  p+3 + d*(2*overhead p*(R:ℝ)^exponent p w + 3)

private theorem cross_le (R S : ℕ) (w : ℝ) (ks : List I) (f : I → Strip V K)
    (hr : 1 ≤ R) (hw : 2 ≤ w) (hf : ∀ i ∈ ks, (f i).length ≤ R) :
    splitPrice R S w (ks.map f) ≤ overhead ks.length * ((S:ℝ) * (R:ℝ)^exponent ks.length w) := by
  have ha : ∀ p ∈ ks.map f, p.length ≤ R := by
    intro p h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact hf i hi
  rw [splitPrice, List.length_map]
  split
  next hp =>
    have e : exponent ks.length w = (ks.length : ℝ) := by
      simp [exponent, show ks.length / 2 = 0 by omega]
    rw [e, Real.rpow_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold overhead; linarith [Nat.cast_nonneg (α := ℝ) ks.length])
      (by positivity)
  next hn =>
    have hp := le_of_not_gt hn
    have he := rectCost_le R S w _ (by simpa) hr hw ha
    rw [List.length_map] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (charge_le _ _ _ _ (by positivity) (by exact_mod_cast hr) hp hw)
      (by unfold overhead; positivity))

theorem traversal_le (R : ℕ) (w : ℝ) (ks : List I) (d : ℕ) (vs : List V)
    (a : I → Store V K d) (hr : 1 ≤ R) (hw : 2 ≤ w)
    (hd : vs.length ≤ 2^d) (hf : ∀ i ∈ ks, Fits R d (a i)) :
    traversal R w ks d vs a ≤ vs.length * traversalRate d ks.length R w := by
  induction d generalizing vs with
  | zero =>
    rw [pow_zero] at hd
    interval_cases e : vs.length <;> simp [traversal, traversalRate, e]
  | succ d ih =>
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2 ^ d := by simp only [left, List.length_take]; omega
    have h₂ : (right vs).length ≤ 2 ^ d := by simp only [right, List.length_drop]; omega
    simp only [traversal]
    refine (add_le_add (add_le_add (add_le_add (add_le_add
      (ih _ _ h₁ (fun i hi => (hf i hi).2.2.1)) (ih _ _ h₂ (fun i hi => (hf i hi).2.2.2)))
      (cross_le R _ w ks _ hr hw (fun i hi => (hf i hi).1)))
      (cross_le R _ w ks _ hr hw (fun i hi => (hf i hi).2.1))) le_rfl).trans_eq ?_
    rw [← add_mul, ← Nat.cast_add, ← List.length_append, join]
    unfold traversalRate
    push_cast
    ring

variable [DecidableEq V] [Fintype V] [Field K]

def work (o : Order V) (N : V → List V) (ks : List (List (V → K))) (R : ℕ) (w : ℝ) : ℝ :=
  let a := Sparse.buildOver K N (depth o) o.vertices
  Sparse.prices N w (depth o) o.vertices +
    ((ks.map (chainCost o a)).sum : ℕ) +
    traversal R w ks (depth o) o.vertices (stored o a)

def internal (ks : List (List (V → K))) := (ks.map List.length).sum

private theorem paths_le (o : Order V) (N : V → List V) (ks : List (List (V → K))) (r R : ℕ)
    (h : bounded (Sparse.host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) :
    (ks.map (chainCost o (Sparse.buildOver K N (depth o) o.vertices))).sum ≤
      internal ks * o.vertices.length * pathRate (depth o) r R := by
  induction ks with
  | nil => simp [internal]
  | cons ws ks ih =>
    have ht := ih (fun z hz => hf _ (List.mem_cons_of_mem _ hz))
    have he := chainCost_le _ _ ws r R (Sparse.over_fits K _ _ _ _ h) (hf _ (by simp))
    simp only [internal, List.map_cons, List.sum_cons, add_mul] at *
    exact Nat.add_le_add he ht

/-- From raw lists, price every sparse batch, path extension, orientation,
feature pair and leaf under the indicated square-product and rank prices. -/
theorem work_le (o : Order V) (N : V → List V) (ks : List (List (V → K))) (r R : ℕ) (w : ℝ)
    (hr : 1 ≤ r) (hR : 1 ≤ R) (hw : 2 ≤ w)
    (h : bounded (Sparse.host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) :
    work o N ks R w ≤
      (Sparse.probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
       Sparse.rowRate V (Fintype.card V) r w * Fintype.card V * depth o) +
      ((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) +
      o.vertices.length * traversalRate (depth o) ks.length R w := by
  refine add_le_add (add_le_add (Sparse.totalPrice N o r w hw hr h)
    (Nat.cast_le.mpr (paths_le o N ks r R h hf)))
    (traversal_le _ _ _ _ _ _ hR hw (Nat.le_pow_clog (by decide) _) ?_)
  exact fun ws hm => weaken (flip_fits (chain_fits o _ ws r
    (Sparse.over_fits K _ _ _ _ h))) (hf ws hm)

end DyadicRank.Hier
