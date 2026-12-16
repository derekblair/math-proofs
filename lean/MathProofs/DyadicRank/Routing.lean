import MathProofs.DyadicRank.FromLists
import MathProofs.DyadicRank.ProjectionCost

/-! Sum the costs of the actual candidate sets over both directions of
the host tree. Distinct neighbor incidences are consumed at most once. -/
noncomputable section
namespace DyadicRank.Sparse
open Finset
variable {V : Type} [DecidableEq V]

def arcs (N : V → List V) (s t : Finset V) := ∑ i ∈ s, ((N i).toFinset ∩ t).card

theorem arcs_split (N : V → List V) {l r : Finset V} (h : Disjoint l r) :
    arcs N (l ∪ r) (l ∪ r) = arcs N l l + arcs N r r + arcs N l r + arcs N r l := by
  have he (s : Finset V) : arcs N s (l ∪ r) = arcs N s l + arcs N s r := by
    unfold arcs
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [inter_union_distrib_left, card_union_of_disjoint (h.mono inter_subset_right inter_subset_right)]
  rw [he, arcs, arcs, sum_union h, sum_union h]
  unfold arcs
  omega

variable [Fintype V]

def cutPrice (N : V → List V) (w : ℝ) (s t : Finset V) :=
  factorPrice (support N s t) (listing s) w

def prices (N : V → List V) (w : ℝ) : ℕ → List V → ℝ
  | 0, _ => 0
  | d+1, vs =>
    let l := left vs
    let r := right vs
    prices N w d l + prices N w d r + cutPrice N w l.toFinset r.toFinset +
        cutPrice N w r.toFinset l.toFinset

def probeRate (n r : ℕ) : ℝ := ((Nat.clog 2 n : ℝ)+1) * (2 * (r:ℝ)) + r

def rowRate (V : Type) [Fintype V] (n r : ℕ) (w : ℝ) : ℝ :=
  ((Nat.clog 2 n : ℝ)+1) * logs n (limit V) * (2 * (r:ℝ))^w +
    8 * logs (n+1) (limit V) * (r:ℝ)^w

theorem cutPrice_le (N : V → List V) (r : ℕ) (w : ℝ) (s t : Finset V)
    (hw : 2 ≤ w) (hr : 1 ≤ r) (h : (cut (host N) s t).rank ≤ r) :
    cutPrice N w s t ≤ probeRate (Fintype.card V) r * arcs N s t +
      rowRate V (Fintype.card V) r w * s.card := by
  have hb : (data (support N s t)).rank ≤ r := by
    rw [rows_eq]
    exact (Matrix.rank_submatrix_le _ _ _).trans h
  have hm : mass (support N s t) univ = arcs N s t :=
    sum_attach s (fun i => ((N i).toFinset ∩ t).card)
  have he := factorPrice_le (support N s t) (listing s) r (Fintype.card V) w hw hb hr
    (by rw [Fintype.card_coe]; exact card_le_univ _)
  rw [Fintype.card_coe, hm] at he
  refine he.trans_eq ?_
  unfold probeRate rowRate
  ring

private theorem prices_le (N : V → List V) (r : ℕ) (w : ℝ) (d : ℕ) (vs : List V)
    (hw : 2 ≤ w) (hr : 1 ≤ r) (h : bounded (host N) r d vs) (hn : vs.Nodup) :
    prices N w d vs ≤ probeRate (Fintype.card V) r * arcs N vs.toFinset vs.toFinset +
      rowRate V (Fintype.card V) r w * vs.toFinset.card * d := by
  induction d generalizing vs with
  | zero =>
    rw [prices]
    unfold probeRate rowRate
    positivity
  | succ d ih =>
    rw [prices]
    obtain ⟨hx,hy,hl,hr'⟩ := split_bounds h
    obtain ⟨nl,nr,hj⟩ := shores hn
    refine (add_le_add (add_le_add (add_le_add (ih _ hl nl) (ih _ hr' nr))
      (cutPrice_le _ _ _ _ _ hw hr hx)) (cutPrice_le _ _ _ _ _ hw hr hy)).trans_eq ?_
    rw [← partition vs, arcs_split N hj, card_union_of_disjoint hj]
    push_cast
    ring

/-- The input length counts repeats and loops. This overestimates
the support mass and requires no promise on normalization of the lists. -/
theorem totalPrice (N : V → List V) (o : Order V) (r : ℕ) (w : ℝ)
    (hw : 2 ≤ w) (hr : 1 ≤ r) (h : bounded (host N) r (depth o) o.vertices) :
    prices N w (depth o) o.vertices ≤
      probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
      rowRate V (Fintype.card V) r w * Fintype.card V * depth o := by
  have hb := prices_le N r w _ _ hw hr h o.nodup
  rw [o.covers, card_univ] at hb
  refine hb.trans (add_le_add ?_ le_rfl)
  have ha : arcs N univ univ ≤ ∑ i, (N i).length :=
    sum_le_sum fun i _ => (card_le_card inter_subset_left).trans (N i).toFinset_card_le
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by unfold probeRate; positivity)

end DyadicRank.Sparse
