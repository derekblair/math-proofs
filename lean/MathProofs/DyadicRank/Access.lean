import MathProofs.DyadicRank.RouteTree

/-! Sum row fetches, key inspections and overlap adder columns over
all the recorded Gram batches and the final projection. -/
noncomputable section
namespace DyadicRank.Route
open Finset Sparse
variable {n : ℕ}

private theorem rounds_pos (d : ℕ) : 1 ≤ rounds d (limit (Fin n)) := by
  let W := limit (Fin n)
  have hp : 0 < W := Nat.lt_of_succ_le (le_max_left _ _)
  have hb : 0 < Gram.cap d W := Nat.mul_pos (Nat.factorial_pos _) (pow_pos hp _)
  let l := moduli 1 (Gram.cap d W)
  have he : 2 * Gram.cap d W < l.prod := (moduli_spec 1 _ Nat.one_pos).2.2.2
  change 1 ≤ l.length
  revert he
  generalize l = xs
  intro he
  cases xs with
  | nil => simp at he ⊢; omega
  | cons => simp

def rate (n : ℕ) : ℝ := 2*((height n:ℝ)+1)

theorem batch_le (N : Input n) (xs ys : List (Fin n)) (s : Finset xs.toFinset) :
    (queryCost xs (panel N xs ys).1 s s : ℝ) ≤
      rate n * Sparse.charge (support N xs.toFinset ys.toFinset) 2 s := by
  rw [query_eq]
  unfold rate Sparse.charge probes
  push_cast
  rw [Real.rpow_two]
  have h : (1:ℝ) ≤ rounds s.card (limit (Fin n)) := by exact_mod_cast rounds_pos _
  have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ (s.card:ℝ)^2 by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) (by positivity))
  have h₂ := show 0 ≤ ((height n:ℝ)+1) * s.card * mass (support N xs.toFinset ys.toFinset) s
    by positivity
  linarith

def queries (N : Input n) (xs ys : List (Fin n)) (b : Panel n) :=
  let t := plan (support N xs.toFinset ys.toFinset) (listing xs.toFinset)
  (t.batches.map (fun s => queryCost xs b s s)).sum + queryCost xs b univ t.ids

theorem queries_le (N : Input n) (xs ys : List (Fin n)) (r : ℕ)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) :
    (queries N xs ys (panel N xs ys).1 : ℝ) ≤
      rate n * (cutPrice N 2 xs.toFinset ys.toFinset + (xs.length:ℝ)*r) := by
  let R := support N xs.toFinset ys.toFinset
  let t := plan R (listing xs.toFinset)
  have he (bs : List (Finset xs.toFinset)) :
      ((bs.map (fun s => queryCost xs (panel N xs ys).1 s s)).sum : ℕ) ≤
      rate n * (bs.map (Sparse.charge R 2)).sum := by
    induction bs with
    | nil => simp
    | cons s bs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
      exact add_le_add (batch_le N xs ys s) ih
  have ht : t.ids.card ≤ r := by
    change (plan R (listing xs.toFinset)).ids.card ≤ r
    rw [(factor _ _).1, rows_eq]
    exact (Matrix.rank_submatrix_le _ _ _).trans hr
  have hf : (t.ids.card:ℝ) * Fintype.card xs.toFinset ≤ (xs.length:ℝ)*r := by
    rw [Fintype.card_coe, mul_comm]
    exact_mod_cast Nat.mul_le_mul xs.toFinset_card_le ht
  have h₁ : 0 ≤ projectionPrice (Fin n) (Fintype.card xs.toFinset) t.ids.card 2 := by
    unfold projectionPrice tiled
    split <;> positivity
  have h₁' : 0 ≤ adjugatePrice (Fin n) t.ids.card := adjugatePrice_nonneg _ _
  have h₁'' : 0 ≤ crtPrice (Fin n) (Fintype.card xs.toFinset) t.ids.card := crtPrice_nonneg _ _ _
  change (((t.batches.map (fun s => queryCost xs (panel N xs ys).1 s s)).sum +
    queryCost xs (panel N xs ys).1 univ t.ids : ℕ) : ℝ) ≤ rate n *
    (factorPrice R (listing xs.toFinset) 2 + _)
  rw [Nat.cast_add, query_eq, card_univ]
  change _ ≤ rate n * (bill R 2 t + (t.ids.card : ℝ) * (mass R univ : ℝ) +
    projectionPrice (Fin n) (Fintype.card xs.toFinset) t.ids.card 2 +
    adjugatePrice (Fin n) t.ids.card + crtPrice (Fin n) (Fintype.card xs.toFinset) t.ids.card +
    ((xs.length : ℝ) * (r : ℝ)))
  have h₂ : 0 ≤ (t.ids.card:ℝ)*mass R univ := by positivity
  have ha := he t.batches
  change _ ≤ rate n * bill R 2 t at ha
  push_cast at ha ⊢
  unfold rate at *
  have hp : 0 ≤ (height n:ℝ)+1 := by positivity
  unfold R at *
  linarith [mul_le_mul_of_nonneg_left hf hp, mul_nonneg hp h₁, mul_nonneg hp h₁', mul_nonneg hp h₁'',
    mul_nonneg hp h₂]

end DyadicRank.Route
