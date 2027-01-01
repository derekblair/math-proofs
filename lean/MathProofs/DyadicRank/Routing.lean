import MathProofs.DyadicRank.FromLists
import MathProofs.DyadicRank.ProjectionCost

/-! Sum the costs of the actual candidate sets over both directions of
the host tree. Distinct neighbor incidences are consumed at most once. The
abstract price of a cut is its membership tests plus a probe-free price, and
each part is summed over the host tree on its own. The probe-free price
includes the adjugates of the projections and the reconstruction of their
stored tables at the schoolbook exponent. -/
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

/-- The row rate at exponent `w`: the eliminations of the merges at `w`, the
tile products of the projections at `w`, the adjugates of the projections and
the reconstruction of their stored tables at the schoolbook exponent, per
vertex and per level. -/
def rowRate (V : Type) [Fintype V] (n r : ℕ) (w : ℝ) : ℝ :=
  ((Nat.clog 2 n : ℝ)+1) * logs n (limit V) * (2 * (r:ℝ))^w +
  8 * logs (n+1) (limit V) * (r:ℝ)^w + 18 * logs (n+1) (limit V) * (r:ℝ)^3 +
  143 * (logs (n+1) (limit V) : ℝ)^2 * (r:ℝ)^3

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

/-- The membership tests of the plan of one directed cut. -/
def cutTests (N : V → List V) (s t : Finset V) : ℕ :=
  tests (support N s t) (plan (support N s t) (listing s))

/-- The membership tests of the plans of both orientations at every split. -/
def testsWords (N : V → List V) : ℕ → List V → ℕ
  | 0, _ => 0
  | d+1, vs =>
    let l := left vs
    let r := right vs
    testsWords N d l + testsWords N d r +
      cutTests N l.toFinset r.toFinset + cutTests N r.toFinset l.toFinset

omit [Fintype V] in
/-- The plan of one directed cut without its support probes. -/
def cutElim (N : V → List V) (w : ℝ) (s t : Finset V) :=
  factorElim (support N s t) (listing s) w

theorem cutPrice_eq (N : V → List V) (w : ℝ) (s t : Finset V) :
    cutPrice N w s t = (cutTests N s t : ℝ) + cutElim N w s t := by
  simp only [cutPrice, cutTests, cutElim]
  exact factorPrice_eq _ _ _

theorem cutElim_le (N : V → List V) (r : ℕ) (w : ℝ) (s t : Finset V)
    (hw : 2 ≤ w) (hr : 1 ≤ r) (h : (cut (host N) s t).rank ≤ r) :
    cutElim N w s t ≤ (r:ℝ) * arcs N s t +
      rowRate V (Fintype.card V) r w * s.card := by
  have hb : (data (support N s t)).rank ≤ r := by
    rw [rows_eq]
    exact (Matrix.rank_submatrix_le _ _ _).trans h
  have hm : mass (support N s t) univ = arcs N s t :=
    sum_attach s (fun i => ((N i).toFinset ∩ t).card)
  have he := factorElim_le (support N s t) (listing s) r (Fintype.card V) w hw hb hr
    (by rw [Fintype.card_coe]; exact card_le_univ _)
  rw [Fintype.card_coe, hm] at he
  refine he.trans_eq ?_
  unfold rowRate
  ring

omit [Fintype V] in
/-- The plans of both orientations at every split, without the probes. -/
def pricesElim (N : V → List V) (w : ℝ) : ℕ → List V → ℝ
  | 0, _ => 0
  | d+1, vs =>
    let l := left vs
    let r := right vs
    pricesElim N w d l + pricesElim N w d r +
      cutElim N w l.toFinset r.toFinset + cutElim N w r.toFinset l.toFinset

/-- The abstract price of a host list is its membership tests plus the
probe-free price. -/
theorem prices_eq (N : V → List V) (w : ℝ) (d : ℕ) (vs : List V) :
    prices N w d vs = (testsWords N d vs : ℝ) + pricesElim N w d vs := by
  induction d generalizing vs with
  | zero => simp [prices, testsWords, pricesElim]
  | succ d ih =>
    rw [prices, testsWords, pricesElim, ih (left vs), ih (right vs), cutPrice_eq, cutPrice_eq]
    push_cast
    ring

/-- The membership tests of the plan of one directed cut: at most
`(⌈log₂|V|⌉+1)·2r` times its directed incidences. -/
theorem cutTests_le (N : V → List V) (r : ℕ) (hr : 1 ≤ r) (s t : Finset V)
    (h : (cut (host N) s t).rank ≤ r) :
    cutTests N s t ≤ (Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * arcs N s t := by
  have hb : (data (support N s t)).rank ≤ r := by
    rw [rows_eq]
    exact (Matrix.rank_submatrix_le _ _ _).trans h
  have hm : mass (support N s t) univ = arcs N s t :=
    sum_attach s (fun i => ((N i).toFinset ∩ t).card)
  have hd : depth (listing s) ≤ Nat.clog 2 (Fintype.card V) := by
    rw [listing_depth]
    exact Nat.clog_mono_right 2 (card_le_univ s)
  have he := plan_tests (support N s t) (listing s) r hb hr
  rw [hm] at he
  have hd : (depth (listing s) : ℝ) + 1 ≤ (Nat.clog 2 (Fintype.card V) : ℝ) + 1 := by
    rw [listing_depth]
    exact_mod_cast Nat.add_le_add (Nat.clog_mono_right 2 (card_le_univ s)) (le_refl 1)
  refine (Nat.cast_le (α := ℝ)).mp ?_
  unfold cutTests
  calc ((tests (support N s t) (plan (support N s t) (listing s)) : ℕ) : ℝ)
      ≤ ((depth (listing s) : ℝ)+1) * ((2 * (r:ℝ)) * (arcs N s t : ℝ)) := he
    _ ≤ ((Nat.clog 2 (Fintype.card V) : ℝ)+1) * ((2 * (r:ℝ)) * (arcs N s t : ℝ)) :=
      mul_le_mul_of_nonneg_right hd (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    _ = (((Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * arcs N s t : ℕ) : ℝ) := by
      push_cast
      ring

/-- The membership tests of the plans at every split: at most
`(⌈log₂|V|⌉+1)·2r` times the directed incidences. Every incidence crosses
exactly one split. -/
theorem testsWords_le (N : V → List V) (r : ℕ) (hr : 1 ≤ r) (d : ℕ) (vs : List V)
    (h : bounded (host N) r d vs) (hn : vs.Nodup) :
    testsWords N d vs ≤
      (Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * arcs N vs.toFinset vs.toFinset := by
  induction d generalizing vs with
  | zero => simp [testsWords]
  | succ d ih =>
    obtain ⟨hx,hy,hl,hr'⟩ := split_bounds h
    obtain ⟨nl,nr,hj⟩ := shores hn
    have c₁ := cutTests_le N r hr _ _ hx
    have c₂ := cutTests_le N r hr _ _ hy
    rw [testsWords]
    refine (add_le_add (add_le_add (add_le_add (ih _ hl nl) (ih _ hr' nr)) c₁) c₂).trans_eq ?_
    rw [← partition vs, arcs_split N hj]
    ring

/-- The membership tests of all plans of a host: at most
`(⌈log₂|V|⌉+1)·2r` times the input length, which counts repeats and loops. -/
theorem testsWords_total (N : V → List V) (o : Order V) (r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices) :
    testsWords N (depth o) o.vertices ≤
      (Nat.clog 2 (Fintype.card V) + 1) * (2 * r) * ∑ i, (N i).length := by
  have hb := testsWords_le N r hr (depth o) o.vertices h o.nodup
  rw [o.covers] at hb
  refine hb.trans (Nat.mul_le_mul_left _ ?_)
  exact sum_le_sum fun i _ => (card_le_card inter_subset_left).trans (N i).toFinset_card_le

private theorem pricesElim_le (N : V → List V) (r : ℕ) (w : ℝ) (d : ℕ) (vs : List V)
    (hw : 2 ≤ w) (hr : 1 ≤ r) (h : bounded (host N) r d vs) (hn : vs.Nodup) :
    pricesElim N w d vs ≤ (r:ℝ) * arcs N vs.toFinset vs.toFinset +
      rowRate V (Fintype.card V) r w * vs.toFinset.card * d := by
  induction d generalizing vs with
  | zero =>
    rw [pricesElim]
    unfold rowRate
    positivity
  | succ d ih =>
    rw [pricesElim]
    obtain ⟨hx,hy,hl,hr'⟩ := split_bounds h
    obtain ⟨nl,nr,hj⟩ := shores hn
    refine (add_le_add (add_le_add (add_le_add (ih _ hl nl) (ih _ hr' nr))
      (cutElim_le _ _ _ _ _ hw hr hx)) (cutElim_le _ _ _ _ _ hw hr hy)).trans_eq ?_
    rw [← partition vs, arcs_split N hj, card_union_of_disjoint hj]
    push_cast
    ring

/-- The plans of a host without their probes: at most `r` times the input
length plus the row rate over every vertex at every level. -/
theorem totalElimPrice (N : V → List V) (o : Order V) (r : ℕ) (w : ℝ)
    (hw : 2 ≤ w) (hr : 1 ≤ r) (h : bounded (host N) r (depth o) o.vertices) :
    pricesElim N w (depth o) o.vertices ≤
      (r:ℝ) * ((∑ i, (N i).length : ℕ) : ℝ) +
      rowRate V (Fintype.card V) r w * Fintype.card V * depth o := by
  have hb := pricesElim_le N r w _ _ hw hr h o.nodup
  rw [o.covers, card_univ] at hb
  refine hb.trans (add_le_add ?_ le_rfl)
  have ha : arcs N univ univ ≤ ∑ i, (N i).length :=
    sum_le_sum fun i _ => (card_le_card inter_subset_left).trans (N i).toFinset_card_le
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by positivity)

end DyadicRank.Sparse
