import MathProofs.DyadicRank.MomentTagCost

/-! Pay once for each directed sibling rectangle. In the two
orientations each vertex is sampled once and is a candidate column
once. Distinct arcs contribute at most once in the entire tree. -/
noncomputable section
namespace DyadicRank.MomentTag
open Finset Sparse
variable {V : Type} [DecidableEq V] [Fintype V]

def incidence (n r : ℕ) := ((Nat.clog 2 n : ℝ) + 1) * (2 * (r : ℝ))

def candidate (n r : ℕ) (w : ℝ) :=
  ((Nat.clog 2 n : ℝ) + 1) * logs n (max 1 n) * (2 * (r : ℝ))^w

def price (N : V → List V) (w : ℝ) (s t : Finset V) :=
  bill (incoming N s t) w (plan (incoming N s t) (listing t)) +
    ((∑ x ∈ s, (sample N s t x).2 : ℕ) : ℝ)

theorem price_le (N : V → List V) (w : ℝ) (s t : Finset V) {r : ℕ}
    (hr : 1 ≤ r) (hw : 0 < w) (h : (cut (host N) s t).rank ≤ r) :
    price N w s t ≤ incidence (Fintype.card V) r * arcs N s t +
      candidate (Fintype.card V) r w * t.card + (r : ℝ) * s.card := by
  have ht := Nat.clog_mono_right 2 (card_le_univ t)
  have hl : logs t.card (limit V) ≤ logs (Fintype.card V) (limit V) := by
    unfold logs
    omega
  have hb : bill (incoming N s t) w (plan (incoming N s t) (listing t)) ≤
      ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) *
        (2 * (r : ℝ) * arcs N s t +
          t.card * (logs (Fintype.card V) (limit V) : ℝ) * (2 * (r : ℝ))^w) := by
    refine (select_cost N s t r w hr hw h).trans ?_
    gcongr
  have hs : (∑ x ∈ s, (sample N s t x).2) ≤ r * s.card := by
    rw [Nat.mul_comm r]
    exact (sample_cost N s t).trans (Nat.mul_le_mul_left _ h)
  refine (add_le_add hb (Nat.cast_le (α := ℝ) |>.mpr hs)).trans_eq ?_
  rw [Nat.cast_mul]
  unfold incidence candidate limit
  ring

def treePrice (N : V → List V) (w : ℝ) : ℕ → List V → ℝ
  | 0, _ => 0
  | d+1, vs =>
    let l := left vs
    let r := right vs
    treePrice N w d l + treePrice N w d r +
      price N w l.toFinset r.toFinset + price N w r.toFinset l.toFinset

theorem tree_le (N : V → List V) (w : ℝ) (d : ℕ) (vs : List V) {r : ℕ}
    (hr : 1 ≤ r) (hw : 0 < w) (h : bounded (host N) r d vs) (hn : vs.Nodup) :
    treePrice N w d vs ≤ incidence (Fintype.card V) r * arcs N vs.toFinset vs.toFinset +
      (candidate (Fintype.card V) r w + r) * vs.toFinset.card * d := by
  induction d generalizing vs with
  | zero =>
    rw [treePrice]
    unfold incidence candidate
    positivity
  | succ d ih =>
    rw [treePrice]
    obtain ⟨hx,hy,hl,hu⟩ := split_bounds h
    obtain ⟨nl,nr,hj⟩ := shores hn
    refine (add_le_add (add_le_add (add_le_add (ih _ hl nl) (ih _ hu nr))
      (price_le _ _ _ _ hr hw hx)) (price_le _ _ _ _ hr hw hy)).trans_eq ?_
    rw [← Sparse.partition vs,arcs_split N hj,card_union_of_disjoint hj]
    push_cast
    ring

theorem total_le (N : V → List V) (o : Order V) (w : ℝ) {r : ℕ}
    (hr : 1 ≤ r) (hw : 0 < w) (h : bounded (host N) r (depth o) o.vertices) :
    treePrice N w (depth o) o.vertices ≤
      incidence (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
      (candidate (Fintype.card V) r w + r) * Fintype.card V * depth o := by
  have hb := tree_le N w _ _ hr hw h o.nodup
  rw [o.covers,card_univ] at hb
  refine hb.trans (add_le_add ?_ le_rfl)
  have ha : arcs N univ univ ≤ ∑ i, (N i).length :=
    sum_le_sum fun i _ => (card_le_card inter_subset_left).trans (N i).toFinset_card_le
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by unfold incidence; positivity)

end DyadicRank.MomentTag
