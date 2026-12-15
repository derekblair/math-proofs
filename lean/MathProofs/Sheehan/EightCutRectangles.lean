import MathProofs.Sheehan.PortCut
import Mathlib.Tactic.Abel

/-!
# Alternating-Rectangle Switching and Size-Free Eight-Cut Criteria

This module formalizes the size-free alternating-rectangle switching theory of PR #149
(`sheehan-eight-alternating-rectangles.md`) unconditionally on finite simple graphs `SimpleGraph V`:

1. **Cyclic ordering of Hamilton cycles (`CycleOrder`):**
   Bidirectional equivalence between edge-set Hamilton cycles `IsHamiltonCycleEdges G R` and
   cyclic vertex bijections `c : Fin n ≃ V` (`3 ≤ n`) with `R = cycleEdges c`.
2. **Single-switch characterization (`single_switch_iff`):**
   Switching an alternating rectangle `(i, j, kind)` on `(G, c)` yields a Hamilton cycle if and
   only if `kind = RectType.twisted` (cross-matching `{a-c, b-d}` rather than separating
   `{a-d, b-c}`), in which case the resulting Hamilton cycle is distinct from `R` and preserves
   all other edges of `R` (in particular, all 8 cut edges).
3. **Orientation covariance and signed-cycle criterion (`signed_cycle_second_hamilton`):**
   Given reference orientations on red path intervals, any closed walk in the signed rectangle
   multigraph with odd count of `+1`-signed rectangles (i.e., `∏ (-σ) = -1`, including two
   opposite-sign rectangles between the same pair of intervals — even if rectangles share vertices)
   forces an individually Hamiltonian rectangle and hence a second Hamilton cycle preserving all
   non-switched edges of `R`.
4. **Double-switch interlacement (`double_switch_interlacing_second_hamilton`), same-pair order
   correlation (`same_pair_order_correlation_second_hamilton`), and complete-6-pair theorem
   (`complete_six_pairs_second_hamilton`):**
   Two vertex-disjoint interlacing rectangles (`A, B, A, B` around `R`) always yield a second
   Hamilton cycle (either by one single switch or by applying both separating switches together);
   two disjoint same-sign rectangles on the same interval pair with order correlation `-σ` always
   yield a second Hamilton cycle; and any 4 disjoint red intervals with at least one rectangle on
   every pair among the 6 pairs yield a second Hamilton cycle.
5. **Exact ear-lemma characterization for pairwise vertex-disjoint pools (`disjoint_pool_switch_iff`):**
   A nonempty subset of a pairwise vertex-disjoint pool `P` of alternating rectangles switches `R`
   to a Hamilton cycle if and only if `P` contains an individually Hamiltonian rectangle or a pair
   of interlacing rectangles.
6. **Explicit unbounded odd-length shore family (`oddShore_blue_disjoint_red` and
   `oddShore_realization_second_hamilton`):**
   For every `k : ℕ` (even `L = 2 * k + 6 ≥ 6`, odd shore order `L + 9 = 2 * k + 15`), the
   explicit blue cycle on `Fin (2 * k + 15)` is edge-disjoint from the four red paths `A, B, C, d`
   and forces a second Hamilton cycle in every simple-graph realization preserving all cut edges.
-/

open Finset
open scoped Classical

namespace Sheehan

namespace EightCutRectangles

/-! ### Section 1: Cyclic Ordering of Hamilton Cycles -/

section CycleOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `i`-th red edge `s(c i, c (i + 1))` of a cyclic ordering `c : Fin n ≃ V`. -/
def redEdge {n : ℕ} [NeZero n] (c : Fin n ≃ V) (i : Fin n) : Sym2 V :=
  s(c i, c (i + 1))

/-- The undirected edge set of a cyclic ordering `c : Fin n ≃ V`. -/
def cycleEdges {n : ℕ} [NeZero n] (c : Fin n ≃ V) : Finset (Sym2 V) :=
  univ.image fun i : Fin n => redEdge c i

/-- Helper: `(1 : Fin n).val = 1` whenever `2 ≤ n`. -/
private lemma fin_val_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

/-- Helper: `(b - a).val = b.val - a.val` whenever `a.val ≤ b.val` in `Fin n`. -/
private lemma fin_val_sub_of_le {n : ℕ} [NeZero n] {a b : Fin n} (h : a.1 ≤ b.1) :
    (b - a).1 = b.1 - a.1 := by
  have hb := b.isLt; have ha := a.isLt
  rw [Fin.sub_def]
  change (n - a.1 + b.1) % n = b.1 - a.1
  by_cases h0 : a.1 = 0
  · simp [h0, Nat.mod_eq_of_lt hb]
  · have hsum : n - a.1 + b.1 = (b.1 - a.1) + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Helper: in `Fin n` with `3 ≤ n`, `i + 1 ≠ i` and `i - 1 ≠ i` and `i + 1 ≠ i - 1`. -/
lemma fin_succ_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin n) = 0 := by
    have := congrArg (fun x => x - i) h
    simpa using this
  have hv : (1 : Fin n).val = 0 := congrArg Fin.val h1
  rw [fin_val_one (by omega)] at hv
  omega

lemma fin_pred_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i - 1 ≠ i := by
  intro h
  have := congrArg (· + 1) h
  simp only [sub_add_cancel] at this
  exact fin_succ_ne_self hn i this.symm

lemma fin_succ_ne_pred {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i - 1 := by
  intro h
  have h2 : (2 : Fin n) = 0 := by
    have := congrArg (fun x => x - i + 1) h
    have h1 : (i + 1) - i + 1 = (2 : Fin n) := by
      have : (2 : Fin n) = 1 + 1 := by
        ext; rw [Fin.val_add, fin_val_one (by omega)]
        change 2 % n = (1 + 1) % n; rfl
      rw [this]; abel
    have h2' : (i - 1) - i + 1 = (0 : Fin n) := by abel
    rw [h1, h2'] at this
    exact this
  have hv : (2 : Fin n).val = 0 := congrArg Fin.val h2
  have hval2 : (2 : Fin n).val = 2 := by
    change 2 % n = 2
    exact Nat.mod_eq_of_lt (by omega)
  omega

omit [Fintype V] [DecidableEq V] in
/-- For `3 ≤ n`, the map `i ↦ redEdge c i` is injective on `Fin n`. -/
lemma redEdge_injective {n : ℕ} [NeZero n] (hn : 3 ≤ n) (c : Fin n ≃ V) :
    Function.Injective (redEdge c) := by
  intro i j hEq
  unfold redEdge at hEq
  rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact c.injective h1
  · exfalso
    have hi : i = j + 1 := c.injective h1
    have hj : i + 1 = j := c.injective h2
    have h2' : j + 1 = j - 1 := by
      rw [← hi]
      have : i = j - 1 := eq_sub_of_add_eq hj
      exact this
    exact fin_succ_ne_pred hn j h2'

omit [Fintype V] [DecidableEq V] in
/-- Exact membership of a vertex in `redEdge c i`. -/
lemma mem_redEdge_iff {n : ℕ} [NeZero n] (c : Fin n ≃ V) (i k : Fin n) :
    c k ∈ redEdge c i ↔ k = i ∨ k = i + 1 := by
  simp [redEdge, Sym2.mem_iff, c.injective.eq_iff]

omit [Fintype V] in
/-- Every vertex `c k` is incident to exactly the two red edges `redEdge c (k - 1)` and
`redEdge c k` in `cycleEdges c`. -/
lemma inc_cycleEdges_eq_pair {n : ℕ} [NeZero n] (_hn : 3 ≤ n) (c : Fin n ≃ V) (k : Fin n) :
    ((cycleEdges c).filter fun e => c k ∈ e) = {redEdge c (k - 1), redEdge c k} := by
  ext e
  simp only [cycleEdges, mem_filter, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨i, rfl⟩, hk⟩
    rcases (mem_redEdge_iff c i k).mp hk with rfl | rfl
    · exact Or.inr rfl
    · left; congr 1; abel
  · rintro (rfl | rfl)
    · refine ⟨⟨k - 1, rfl⟩, ?_⟩
      rw [mem_redEdge_iff]; right; abel
    · refine ⟨⟨k, rfl⟩, ?_⟩
      rw [mem_redEdge_iff]; left; rfl

/-- Rotating a cyclic ordering `c` by `r : Fin n` preserves `cycleEdges`. -/
def rotateCycle {n : ℕ} [NeZero n] (c : Fin n ≃ V) (r : Fin n) : Fin n ≃ V :=
  (Equiv.addLeft r).trans c

omit [Fintype V] in
lemma cycleEdges_rotate {n : ℕ} [NeZero n] (c : Fin n ≃ V) (r : Fin n) :
    cycleEdges (rotateCycle c r) = cycleEdges c := by
  ext e
  simp only [cycleEdges, rotateCycle, redEdge, Equiv.trans_apply, Equiv.coe_addLeft,
    mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨r + i, by rw [add_assoc]⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j - r, ?_⟩
    have h1 : r + (j - r) = j := by abel
    have h2 : r + (j - r + 1) = j + 1 := by abel
    rw [h1, h2]

/-- Reversing a cyclic ordering `c` preserves `cycleEdges`. -/
def reverseCycle {n : ℕ} [NeZero n] (c : Fin n ≃ V) : Fin n ≃ V :=
  (Equiv.neg (Fin n)).trans c

omit [Fintype V] in
lemma cycleEdges_reverse {n : ℕ} [NeZero n] (c : Fin n ≃ V) :
    cycleEdges (reverseCycle c) = cycleEdges c := by
  ext e
  simp only [cycleEdges, reverseCycle, redEdge, Equiv.trans_apply, Equiv.neg_apply,
    mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨-(i + 1), ?_⟩
    have h1 : -(i + 1) + 1 = -i := by abel
    rw [h1, Sym2.eq_swap]
  · rintro ⟨j, rfl⟩
    refine ⟨-(j + 1), ?_⟩
    have h1 : -(-(j + 1) + 1) = j := by abel
    rw [neg_neg, h1, Sym2.eq_swap]

omit [Fintype V] in
/-- **Converse**: any cyclic vertex bijection `c : Fin n ≃ V` (`3 ≤ n`) whose consecutive pairs are
edges of `G` yields a Hamilton cycle `cycleEdges c` of `G`. -/
theorem isHamiltonCycleEdges_of_cycleOrder (G : SimpleGraph V) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (c : Fin n ≃ V) (hedges : ∀ i : Fin n, redEdge c i ∈ G.edgeSet) :
    IsHamiltonCycleEdges G (cycleEdges c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases mem_image.mp he with ⟨i, _, rfl⟩
    exact hedges i
  · -- Connectivity: walk from `c 0` to `c k` along `0 → 1 → ... → k`.
    have : Nonempty V := ⟨c 0⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hreach0 : ∀ m : ℕ, (hm : m < n) →
        (SimpleGraph.fromEdgeSet (cycleEdges c : Set (Sym2 V))).Reachable (c 0) (c ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        have hm' : m < n := by omega
        have hstep : (SimpleGraph.fromEdgeSet (cycleEdges c : Set (Sym2 V))).Adj
            (c ⟨m, hm'⟩) (c ⟨m + 1, hm⟩) := by
          rw [SimpleGraph.fromEdgeSet_adj]
          have hsucc : (⟨m, hm'⟩ : Fin n) + 1 = ⟨m + 1, hm⟩ := by
            have h1v : (1 : Fin n).val = 1 := fin_val_one (by omega)
            ext; rw [Fin.val_add, h1v, Nat.mod_eq_of_lt hm]
          refine ⟨?_, fun hEq => fin_succ_ne_self hn ⟨m, hm'⟩ (hsucc ▸ (c.injective hEq).symm)⟩
          rw [← hsucc]
          exact Finset.mem_coe.mpr (mem_image_of_mem (redEdge c) (mem_univ _))
        exact (ih hm').trans hstep.reachable
    have hu : (SimpleGraph.fromEdgeSet (cycleEdges c : Set (Sym2 V))).Reachable (c 0) u := by
      have := hreach0 (c.symm u).val (c.symm u).isLt
      simpa using this
    have hv : (SimpleGraph.fromEdgeSet (cycleEdges c : Set (Sym2 V))).Reachable (c 0) v := by
      have := hreach0 (c.symm v).val (c.symm v).isLt
      simpa using this
    exact hu.symm.trans hv
  · intro v
    have hpair := inc_cycleEdges_eq_pair hn c (c.symm v)
    simp only [Equiv.apply_symm_apply] at hpair
    rw [hpair, card_pair]
    intro hEq
    exact fin_pred_ne_self hn (c.symm v) (redEdge_injective hn c hEq)

/-- **Forward**: every Hamilton cycle `R` in `G` admits a cyclic ordering
`c : Fin (Fintype.card V) ≃ V` with `3 ≤ Fintype.card V` and `R = cycleEdges c`. -/
theorem exists_cycleOrder_of_isHamiltonCycleEdges (G : SimpleGraph V) {R : Finset (Sym2 V)}
    (hR : IsHamiltonCycleEdges G R) :
    ∃ (_ : 3 ≤ Fintype.card V) (_ : NeZero (Fintype.card V)) (c : Fin (Fintype.card V) ≃ V),
      R = cycleEdges c := by
  have hn3 : 3 ≤ Fintype.card V := card_ge_three_of_isHamiltonCycleEdges G hR
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  -- Build a deterministic 2-regular step function `(prev, curr) ↦ (curr, next)` on `R`.
  let M : Multigraph V {e : Sym2 V // e ∈ R} := simpleSubMultigraph G R hR.1
  have htwo_nbrs : ∀ v : V, ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ u₁ ≠ v ∧ u₂ ≠ v ∧
      s(v, u₁) ∈ R ∧ s(v, u₂) ∈ R ∧ ∀ w : V, s(v, w) ∈ R → w = u₁ ∨ w = u₂ := by
    intro v
    obtain ⟨e₁, e₂, h12, hpair⟩ := Finset.card_eq_two.mp (hR.2.2 v)
    have he₁ : e₁ ∈ R.filter fun e => v ∈ e := by rw [hpair]; simp
    have he₂ : e₂ ∈ R.filter fun e => v ∈ e := by rw [hpair]; simp
    rcases mem_filter.mp he₁ with ⟨he₁R, hv₁⟩
    rcases mem_filter.mp he₂ with ⟨he₂R, hv₂⟩
    let u₁ := M.other ⟨e₁, he₁R⟩ v hv₁
    let u₂ := M.other ⟨e₂, he₂R⟩ v hv₂
    have he₁_eq : e₁ = s(v, u₁) := M.ends_eq_mk_other ⟨e₁, he₁R⟩ v hv₁
    have he₂_eq : e₂ = s(v, u₂) := M.ends_eq_mk_other ⟨e₂, he₂R⟩ v hv₂
    have hu₁₂ : u₁ ≠ u₂ := fun h => h12 (he₁_eq.trans (h ▸ he₂_eq.symm))
    refine ⟨u₁, u₂, hu₁₂, M.other_ne ⟨e₁, he₁R⟩ v hv₁, M.other_ne ⟨e₂, he₂R⟩ v hv₂,
      he₁_eq ▸ he₁R, he₂_eq ▸ he₂R, fun w hw => ?_⟩
    have hmem : s(v, w) ∈ ({e₁, e₂} : Finset (Sym2 V)) := by
      rw [← hpair]; exact mem_filter.mpr ⟨hw, by simp⟩
    simp only [mem_insert, mem_singleton, he₁_eq, he₂_eq, Sym2.eq_iff] at hmem
    rcases hmem with (⟨_, rfl⟩ | ⟨hvw, _⟩) | (⟨_, rfl⟩ | ⟨hvw, _⟩)
    · exact Or.inl rfl
    · exact absurd hvw (M.other_ne ⟨e₁, he₁R⟩ v hv₁).symm
    · exact Or.inr rfl
    · exact absurd hvw (M.other_ne ⟨e₂, he₂R⟩ v hv₂).symm
  -- Unique continuation: given `s(prev, curr) ∈ R`, pick the unique `next ≠ prev` with `s(curr, next) ∈ R`.
  have hnext_ex : ∀ prev curr : V, ∃ next : V,
      s(prev, curr) ∈ R → s(curr, next) ∈ R ∧ next ≠ prev := by
    intro prev curr
    obtain ⟨u₁, u₂, h12, _, _, hs1, hs2, _⟩ := htwo_nbrs curr
    by_cases h1 : u₁ = prev
    · exact ⟨u₂, fun _ => ⟨hs2, fun h => h12 (h1.trans h.symm)⟩⟩
    · exact ⟨u₁, fun _ => ⟨hs1, h1⟩⟩
  let step : V × V → V × V := fun p => (p.2, Classical.choose (hnext_ex p.1 p.2))
  obtain ⟨v₀⟩ := hR.2.1.nonempty
  obtain ⟨v₁, _, _, hv₁₀, _, hs01, _, _⟩ := htwo_nbrs v₀
  let seq : ℕ → V := fun k => (step^[k] (v₀, v₁)).1
  have hseq0 : seq 0 = v₀ := rfl
  have hseq1 : seq 1 = v₁ := rfl
  have hseq_pair : ∀ k : ℕ, step^[k] (v₀, v₁) = (seq k, seq (k + 1)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show step^[k + 1] (v₀, v₁) = (seq (k + 1), seq (k + 2))
      have h1 : step^[k + 1] (v₀, v₁) = step (step^[k] (v₀, v₁)) := Function.iterate_succ_apply' step k _
      have h2 : seq (k + 2) = (step (step^[k + 1] (v₀, v₁))).1 := by
        simp [seq, Function.iterate_succ_apply']
      rw [h1, ih] at h2 ⊢
      simp [step] at h2 ⊢
      exact h2.symm
  have hseq_edge_ne : ∀ k : ℕ, s(seq k, seq (k + 1)) ∈ R ∧ seq (k + 2) ≠ seq k := by
    intro k
    induction k with
    | zero =>
      have hspec := Classical.choose_spec (hnext_ex v₀ v₁)
      have h2 : seq 2 = Classical.choose (hnext_ex v₀ v₁) := by
        have := hseq_pair 1
        simp only [Function.iterate_one, step, Prod.mk.injEq] at this
        exact this.2.symm
      rw [hseq0, hseq1, h2]
      exact ⟨hs01, (hspec hs01).2⟩
    | succ k ih =>
      have hspec1 := Classical.choose_spec (hnext_ex (seq k) (seq (k + 1)))
      have h2 : seq (k + 2) = Classical.choose (hnext_ex (seq k) (seq (k + 1))) := by
        have := hseq_pair (k + 1)
        rw [Function.iterate_succ_apply', hseq_pair k] at this
        simp only [step, Prod.mk.injEq] at this
        exact this.2.symm
      have hedge : s(seq (k + 1), seq (k + 2)) ∈ R := h2 ▸ (hspec1 ih.1).1
      have hspec2 := Classical.choose_spec (hnext_ex (seq (k + 1)) (seq (k + 2)))
      have h3 : seq (k + 3) = Classical.choose (hnext_ex (seq (k + 1)) (seq (k + 2))) := by
        have := hseq_pair (k + 2)
        rw [Function.iterate_succ_apply', hseq_pair (k + 1)] at this
        simp only [step, Prod.mk.injEq] at this
        exact this.2.symm
      exact ⟨hedge, h3 ▸ (hspec2 hedge).2⟩
  have hseq_adj_ne : ∀ k : ℕ, seq k ≠ seq (k + 1) := fun k hEq =>
    G.not_isDiag_of_mem_edgeSet (hR.1 _ (hseq_edge_ne k).1) (hEq ▸ Sym2.mk_isDiag_iff.mpr rfl)
  -- By finiteness of `V`, `seq` repeats at some `j > 0`; take the least `j > 0` with `∃ i < j, seq i = seq j`.
  have hrep : ∃ j : ℕ, 0 < j ∧ ∃ i < j, seq i = seq j := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective seq := by
      intro a b hEq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno b (by omega) a hlt hEq
      · exact hno a (by omega) b hgt hEq.symm
    have hcard := Fintype.card_le_of_injective (fun k : Fin (Fintype.card V + 1) => seq k.1)
      (fun a b h => Fin.ext (hinj h))
    rw [Fintype.card_fin] at hcard; omega
  let m := Nat.find hrep
  have hm_spec : 0 < m ∧ ∃ i < m, seq i = seq m := Nat.find_spec hrep
  have hm_min : ∀ j < m, 0 < j → ∀ i < j, seq i ≠ seq j := fun j hjm hj0 i hij => by
    by_contra hEq; exact Nat.find_min hrep hjm ⟨hj0, i, hij, hEq⟩
  -- Prove the first repeat MUST return to `seq 0` (i.e. `i = 0`)!
  have hseq_m_eq_0 : seq m = seq 0 := by
    obtain ⟨i, him, hEq⟩ := hm_spec.2
    by_cases hi0 : i = 0
    · exact hi0 ▸ hEq.symm
    · exfalso
      obtain ⟨u₁, u₂, _, _, _, _, _, hnbrs⟩ := htwo_nbrs (seq i)
      have h1 : s(seq i, seq (i - 1)) ∈ R := by
        rw [Sym2.eq_swap]
        have := (hseq_edge_ne (i - 1)).1
        rwa [Nat.sub_add_cancel (by omega)] at this
      have h2 : s(seq i, seq (i + 1)) ∈ R := (hseq_edge_ne i).1
      have h3 : s(seq i, seq (m - 1)) ∈ R := by
        rw [hEq, Sym2.eq_swap]
        have := (hseq_edge_ne (m - 1)).1
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hne12 : seq (i - 1) ≠ seq (i + 1) := by
        have := (hseq_edge_ne (i - 1)).2
        have heq1 : i - 1 + 2 = i + 1 := by omega
        rw [heq1] at this; exact this.symm
      -- `seq (i - 1), seq (i + 1), seq (m - 1)` all lie in `{u₁, u₂}` so `seq (m - 1)` equals one of the two!
      have hmem12 : seq (m - 1) = seq (i - 1) ∨ seq (m - 1) = seq (i + 1) := by
        rcases hnbrs _ h1 with ha | ha <;> rcases hnbrs _ h2 with hb | hb <;>
          rcases hnbrs _ h3 with hc | hc <;>
        (first | exact absurd (ha.trans hb.symm) hne12
               | exact Or.inl (hc.trans ha.symm)
               | exact Or.inr (hc.trans hb.symm))
      rcases hmem12 with hprev | hsucc
      · exact hm_min (m - 1) (by omega) (by omega) (i - 1) (by omega) hprev.symm
      · by_cases hmi : i + 1 = m - 1
        · -- Then `m = i + 2`, so `seq (i + 2) = seq i`, contradicting `hseq_edge_ne i`!
          have hmi2 : m = i + 2 := by omega
          rw [hmi2] at hEq
          exact (hseq_edge_ne i).2 hEq.symm
        · by_cases hlt : i + 1 < m - 1
          · exact hm_min (m - 1) (by omega) (by omega) (i + 1) hlt hsucc.symm
          · -- `m - 1 < i + 1` and `i < m` forces `m = i + 1`, so `seq i = seq (i + 1)`, impossible!
            have hm1 : m = i + 1 := by omega
            rw [hm1] at hEq
            exact hseq_adj_ne i hEq
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have hcases : m = 1 ∨ m = 2 := by omega
    rcases hcases with hm1 | hm2
    · have h1 : seq 1 = seq 0 := hm1 ▸ hseq_m_eq_0
      exact hseq_adj_ne 0 h1.symm
    · have h2 : seq 2 = seq 0 := hm2 ▸ hseq_m_eq_0
      exact (hseq_edge_ne 0).2 h2
  -- The `m` vertices `S = {seq 0, ..., seq (m - 1)}` are pairwise distinct and closed under `R`-edges!
  have hinj_m : ∀ a b : Fin m, seq a.1 = seq b.1 → a = b := by
    intro a b hEq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hm_min b.1 b.isLt (by omega) a.1 hlt hEq
    · exact hm_min a.1 a.isLt (by omega) b.1 hgt hEq.symm
  let S : Finset V := univ.image fun k : Fin m => seq k.1
  have hS_closed : ∀ u v : V, u ∈ S → s(u, v) ∈ R → v ∈ S := by
    intro u v hu huv
    rcases mem_image.mp hu with ⟨⟨k, hk⟩, _, rfl⟩
    have : NeZero m := ⟨by omega⟩
    obtain ⟨u₁, u₂, _, _, _, _, _, hnbrs⟩ := htwo_nbrs (seq k)
    let kprev : Fin m := ⟨(k + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    let ksucc : Fin m := ⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hkp : s(seq k, seq kprev.1) ∈ R := by
      by_cases hk0 : k = 0
      · subst hk0
        have hval : kprev.1 = m - 1 := by
          dsimp [kprev]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hval, ← hseq_m_eq_0, Sym2.eq_swap]
        have := (hseq_edge_ne (m - 1)).1
        rwa [Nat.sub_add_cancel (by omega)] at this
      · have hval : kprev.1 = k - 1 := by
          dsimp [kprev]
          have h1 : k + m - 1 = (k - 1) + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hval, Sym2.eq_swap]
        have := (hseq_edge_ne (k - 1)).1
        rwa [Nat.sub_add_cancel (by omega)] at this
    have hks : s(seq k, seq ksucc.1) ∈ R := by
      by_cases hkm : k + 1 = m
      · have hval : ksucc.1 = 0 := by dsimp [ksucc]; rw [hkm, Nat.mod_self]
        rw [hval, ← hseq_m_eq_0, ← hkm]; exact (hseq_edge_ne k).1
      · have hval : ksucc.1 = k + 1 := by
          dsimp [ksucc]; exact Nat.mod_eq_of_lt (by omega)
        rw [hval]; exact (hseq_edge_ne k).1
    have hne_ps : seq kprev.1 ≠ seq ksucc.1 := fun h => by
      have hEq : kprev = ksucc := hinj_m kprev ksucc h
      have hv := congrArg Fin.val hEq
      dsimp [kprev, ksucc] at hv
      by_cases hk0 : k = 0
      · subst hk0
        rw [zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · by_cases hkm : k + 1 = m
        · have h1 : k + m - 1 = (k - 1) + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hkm, Nat.mod_self] at hv; omega
        · have h1 : k + m - 1 = (k - 1) + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          omega
    have hv_eq : v = seq kprev.1 ∨ v = seq ksucc.1 := by
      rcases hnbrs _ hkp with ha | ha <;> rcases hnbrs _ hks with hb | hb <;>
        rcases hnbrs _ huv with hc | hc <;>
      (first | exact absurd (ha.trans hb.symm) hne_ps
             | exact Or.inl (hc.trans ha.symm)
             | exact Or.inr (hc.trans hb.symm))
    rcases hv_eq with rfl | rfl
    · exact mem_image_of_mem _ (mem_univ kprev)
    · exact mem_image_of_mem _ (mem_univ ksucc)
  have hS_univ : S = univ := by
    ext v; simp only [mem_univ, iff_true]
    rcases hR.2.1 (seq 0) v with ⟨w⟩
    have hwalk : ∀ {a b : V} (q : (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))).Walk a b),
        a ∈ S → b ∈ S := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        exact ih (hS_closed x y hx hxy.1)
    exact hwalk w (mem_image_of_mem (fun k : Fin m => seq k.1) (mem_univ ⟨0, by omega⟩))
  have hm_eq_card : m = Fintype.card V := by
    have h1 : S.card = m := by
      rw [card_image_of_injective _ hinj_m, card_univ, Fintype.card_fin]
    rw [hS_univ, card_univ] at h1
    exact h1.symm
  let c0 : Fin m ≃ V := Equiv.ofBijective (fun k : Fin m => seq k.1)
    ⟨hinj_m, fun v => by
      have hv : v ∈ S := hS_univ.symm ▸ mem_univ v
      rcases mem_image.mp hv with ⟨k, _, hk⟩
      exact ⟨k, hk⟩⟩
  let c : Fin (Fintype.card V) ≃ V := (finCongr hm_eq_card.symm).trans c0
  refine ⟨hn3, inferInstance, c, ?_⟩
  -- Every `redEdge c i` lies in `R`, and both `cycleEdges c` and `R` have cardinality `|V|` (or 2-regular equality)!
  have hsub : cycleEdges c ⊆ R := by
    intro e he
    rcases mem_image.mp he with ⟨⟨i, hi⟩, _, rfl⟩
    unfold redEdge
    have him : i < m := by omega
    by_cases hlast : i + 1 = Fintype.card V
    · have hsucc : (⟨i, hi⟩ : Fin (Fintype.card V)) + 1 = 0 := by
        ext; rw [Fin.val_add, fin_val_one (by omega), hlast, Nat.mod_self, Fin.val_zero]
      rw [hsucc]
      change s(seq i, seq 0) ∈ R
      rw [← hseq_m_eq_0]
      have hmi : m = i + 1 := by omega
      rw [hmi]; exact (hseq_edge_ne i).1
    · have hsucc : (⟨i, hi⟩ : Fin (Fintype.card V)) + 1 = ⟨i + 1, by omega⟩ := by
        ext; rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by omega : i + 1 < Fintype.card V)]
      rw [hsucc]
      change s(seq i, seq (i + 1)) ∈ R
      exact (hseq_edge_ne i).1
  -- Both `cycleEdges c` and `R` have every vertex of degree 2, and `cycleEdges c ⊆ R`, so `R = cycleEdges c`!
  ext e
  constructor
  · intro heR
    have heG : e ∈ G.edgeSet := hR.1 e heR
    rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e, heG⟩ with ⟨u, v, _, hend⟩
    change e = s(u, v) at hend
    have hdeg_cyc : ((cycleEdges c).filter fun f => u ∈ f).card = 2 := by
      have hpair := inc_cycleEdges_eq_pair hn3 c (c.symm u)
      simp only [Equiv.apply_symm_apply] at hpair
      rw [hpair, card_pair (fun h => fin_pred_ne_self hn3 (c.symm u) (redEdge_injective hn3 c h))]
    have hsub_u : ((cycleEdges c).filter fun f => u ∈ f) ⊆ (R.filter fun f => u ∈ f) :=
      filter_subset_filter _ hsub
    have heq_u : ((cycleEdges c).filter fun f => u ∈ f) = (R.filter fun f => u ∈ f) :=
      eq_of_subset_of_card_le hsub_u (by rw [hdeg_cyc, hR.2.2 u])
    have he_in : e ∈ (cycleEdges c).filter fun f => u ∈ f := by
      rw [heq_u]; exact mem_filter.mpr ⟨heR, by simp [hend]⟩
    exact (mem_filter.mp he_in).1
  · exact fun h => hsub h

end CycleOrder

/-! ### Section 2: Alternating Rectangles and Single-Switch Identity -/

section SingleSwitch

variable {V : Type*} [DecidableEq V]

/-- Switching type of an alternating rectangle relative to the oriented Hamilton cycle `c`.
For red edges `a → b` (`c i → c (i+1)`) and `c' → d` (`c j → c (j+1)`):
- `twisted`: blue cross-matching `{a-c', b-d}` = `{s(c i, c j), s(c (i+1), c (j+1))}` (Hamiltonian).
- `separating`: blue cross-matching `{a-d, b-c'}` = `{s(c i, c (j+1)), s(c (i+1), c j)}` (splits into 2 cycles). -/
inductive RectType : Type
  | twisted
  | separating
  deriving DecidableEq

/-- First blue cross edge of an alternating rectangle of type `kind` at red edges `i, j` on `c`. -/
def RectType.blueEdge1 {n : ℕ} [NeZero n] (c : Fin n ≃ V) (i j : Fin n) : RectType → Sym2 V
  | .twisted => s(c i, c j)
  | .separating => s(c i, c (j + 1))

/-- Second blue cross edge of an alternating rectangle of type `kind` at red edges `i, j` on `c`. -/
def RectType.blueEdge2 {n : ℕ} [NeZero n] (c : Fin n ≃ V) (i j : Fin n) : RectType → Sym2 V
  | .twisted => s(c (i + 1), c (j + 1))
  | .separating => s(c (i + 1), c j)

/-- An alternating rectangle (`C₄`) on `(G, c)` using two vertex-disjoint red edges `i, j : Fin n`
and two blue cross edges in `G.edgeSet \ cycleEdges c`. -/
structure AltRect (G : SimpleGraph V) {n : ℕ} [NeZero n] (c : Fin n ≃ V) where
  i : Fin n
  j : Fin n
  hij_disj : i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i
  kind : RectType
  hblue1 : kind.blueEdge1 c i j ∈ G.edgeSet
  hblue2 : kind.blueEdge2 c i j ∈ G.edgeSet
  hblue1_not_R : kind.blueEdge1 c i j ∉ cycleEdges c
  hblue2_not_R : kind.blueEdge2 c i j ∉ cycleEdges c

/-- First blue edge of an alternating rectangle. -/
def AltRect.blue1 {G : SimpleGraph V} {n : ℕ} [NeZero n] {c : Fin n ≃ V}
    (r : AltRect G c) : Sym2 V :=
  r.kind.blueEdge1 c r.i r.j

/-- Second blue edge of an alternating rectangle. -/
def AltRect.blue2 {G : SimpleGraph V} {n : ℕ} [NeZero n] {c : Fin n ≃ V}
    (r : AltRect G c) : Sym2 V :=
  r.kind.blueEdge2 c r.i r.j

/-- The two red edges removed by switching `r`. -/
def AltRect.redEdges {G : SimpleGraph V} {n : ℕ} [NeZero n] {c : Fin n ≃ V}
    (r : AltRect G c) : Finset (Sym2 V) :=
  {redEdge c r.i, redEdge c r.j}

/-- The two blue edges inserted by switching `r`. -/
def AltRect.blueEdges {G : SimpleGraph V} {n : ℕ} [NeZero n] {c : Fin n ≃ V}
    (r : AltRect G c) : Finset (Sym2 V) :=
  {r.blue1, r.blue2}

/-- The edge set obtained by switching a single alternating rectangle `r` on `c`. -/
def switchRect {G : SimpleGraph V} {n : ℕ} [NeZero n] (c : Fin n ≃ V)
    (r : AltRect G c) : Finset (Sym2 V) :=
  (cycleEdges c \ r.redEdges) ∪ r.blueEdges

/-- Vertex-disjointness of two red edges forces `4 ≤ n`. -/
lemma four_le_of_disj_edges {n : ℕ} [NeZero n] {i j : Fin n}
    (h : i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i) : 4 ≤ n := by
  by_contra hlt
  have hdiff : (j - i).val < n := (j - i).isLt
  have hne0 : (j - i).val ≠ 0 := fun h0 => h.1 (sub_eq_zero.mp (Fin.ext h0)).symm
  have hne1 : (j - i).val ≠ 1 := fun h1 => by
    have hfin : j - i = 1 := Fin.ext (by rw [h1, fin_val_one (by omega)])
    exact h.2.1 (by rw [← hfin]; abel)
  have hne_last : (j - i).val ≠ n - 1 := fun hlast => by
    have hfin : j - i + 1 = 0 := Fin.ext (by
      rw [Fin.val_add, hlast, fin_val_one (by omega), Fin.val_zero]
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self])
    exact h.2.2 (by
      have := congrArg (· + i) hfin
      simpa [sub_add_cancel, add_assoc] using this)
  omega

/-- Rotating `c` by `r.i` yields an equivalent rectangle at positions `(0, r.j - r.i)` with the
same red edges, blue edges, and switched edge set. -/
def AltRect.rotateToZero {G : SimpleGraph V} {n : ℕ} [NeZero n] {c : Fin n ≃ V}
    (r : AltRect G c) : AltRect G (rotateCycle c r.i) where
  i := 0
  j := r.j - r.i
  hij_disj := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact r.hij_disj.1 (sub_eq_zero.mp h.symm).symm
    · intro h; apply r.hij_disj.2.1
      have := congrArg (r.i + ·) h
      simpa [add_sub_cancel] using this
    · intro h; apply r.hij_disj.2.2
      have := congrArg (r.i + ·) h
      have hL : r.i + (r.j - r.i + 1) = r.j + 1 := by abel
      rw [hL, add_zero] at this; exact this
  kind := r.kind
  hblue1 := by
    have h0 : rotateCycle c r.i 0 = c r.i := by simp [rotateCycle]
    have hj : rotateCycle c r.i (r.j - r.i) = c r.j := by simp [rotateCycle, add_sub_cancel]
    have hj1 : rotateCycle c r.i (r.j - r.i + 1) = c (r.j + 1) := by
      simp only [rotateCycle, Equiv.trans_apply, Equiv.coe_addLeft]
      congr 1; abel
    have h := r.hblue1
    cases hk : r.kind <;> rw [hk] at h <;>
      simp only [RectType.blueEdge1, h0, hj, hj1] at h ⊢ <;> exact h
  hblue2 := by
    have h1 : rotateCycle c r.i (0 + 1) = c (r.i + 1) := by simp [rotateCycle]
    have hj : rotateCycle c r.i (r.j - r.i) = c r.j := by simp [rotateCycle, add_sub_cancel]
    have hj1 : rotateCycle c r.i (r.j - r.i + 1) = c (r.j + 1) := by
      simp only [rotateCycle, Equiv.trans_apply, Equiv.coe_addLeft]
      congr 1; abel
    have h := r.hblue2
    cases hk : r.kind <;> rw [hk] at h <;>
      simp only [RectType.blueEdge2, h1, hj, hj1] at h ⊢ <;> exact h
  hblue1_not_R := by
    rw [cycleEdges_rotate]
    have h0 : rotateCycle c r.i 0 = c r.i := by simp [rotateCycle]
    have hj : rotateCycle c r.i (r.j - r.i) = c r.j := by simp [rotateCycle, add_sub_cancel]
    have hj1 : rotateCycle c r.i (r.j - r.i + 1) = c (r.j + 1) := by
      simp only [rotateCycle, Equiv.trans_apply, Equiv.coe_addLeft]; congr 1; abel
    have h := r.hblue1_not_R
    cases hk : r.kind <;> rw [hk] at h <;>
      simp only [RectType.blueEdge1, h0, hj, hj1] at h ⊢ <;> exact h
  hblue2_not_R := by
    rw [cycleEdges_rotate]
    have h1 : rotateCycle c r.i (0 + 1) = c (r.i + 1) := by simp [rotateCycle]
    have hj : rotateCycle c r.i (r.j - r.i) = c r.j := by simp [rotateCycle, add_sub_cancel]
    have hj1 : rotateCycle c r.i (r.j - r.i + 1) = c (r.j + 1) := by
      simp only [rotateCycle, Equiv.trans_apply, Equiv.coe_addLeft]; congr 1; abel
    have h := r.hblue2_not_R
    cases hk : r.kind <;> rw [hk] at h <;>
      simp only [RectType.blueEdge2, h1, hj, hj1] at h ⊢ <;> exact h

lemma switchRect_rotateToZero {G : SimpleGraph V} {n : ℕ} [NeZero n] {c : Fin n ≃ V}
    (r : AltRect G c) :
    switchRect (rotateCycle c r.i) r.rotateToZero = switchRect c r := by
  unfold switchRect AltRect.redEdges AltRect.blueEdges AltRect.blue1 AltRect.blue2
    AltRect.rotateToZero redEdge
  dsimp only
  rw [cycleEdges_rotate]
  have h0 : rotateCycle c r.i 0 = c r.i := by simp [rotateCycle]
  have h1 : rotateCycle c r.i (0 + 1) = c (r.i + 1) := by simp [rotateCycle]
  have hj : rotateCycle c r.i (r.j - r.i) = c r.j := by simp [rotateCycle, add_sub_cancel]
  have hj1 : rotateCycle c r.i (r.j - r.i + 1) = c (r.j + 1) := by
    simp only [rotateCycle, Equiv.trans_apply, Equiv.coe_addLeft]; congr 1; abel
  cases r.kind <;> simp only [RectType.blueEdge1, RectType.blueEdge2, h0, h1, hj, hj1]

/-- Nat-level involution realizing a single twisted switch at `(0, j)`. -/
def singleSwitchVal (j k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k ≤ j then j + 1 - k else k

/-- Involution on `Fin n` realizing a single twisted switch at `(0, j)` (`2 ≤ j`, `j + 2 ≤ n`):
reverses `[1 .. j]` while fixing `0` and `[j + 1 .. n - 1]`. -/
def singleSwitchPerm (n j : ℕ) (_hj2 : 2 ≤ j) (hjn : j + 2 ≤ n) : Fin n ≃ Fin n where
  toFun k := ⟨singleSwitchVal j k.1, by have hk := k.isLt; unfold singleSwitchVal; split_ifs <;> omega⟩
  invFun k := ⟨singleSwitchVal j k.1, by have hk := k.isLt; unfold singleSwitchVal; split_ifs <;> omega⟩
  left_inv k := by
    ext; dsimp only
    by_cases h : 1 ≤ k.1 ∧ k.1 ≤ j
    · have hv : singleSwitchVal j k.1 = j + 1 - k.1 := by
        unfold singleSwitchVal; simp only [h, and_self, ↓reduceIte]
      rw [hv]; unfold singleSwitchVal
      have h' : 1 ≤ j + 1 - k.1 ∧ j + 1 - k.1 ≤ j := by omega
      simp only [h', and_self, ↓reduceIte]; omega
    · have hv : singleSwitchVal j k.1 = k.1 := by
        unfold singleSwitchVal; simp only [h, ↓reduceIte]
      rw [hv]; exact hv
  right_inv k := by
    ext; dsimp only
    by_cases h : 1 ≤ k.1 ∧ k.1 ≤ j
    · have hv : singleSwitchVal j k.1 = j + 1 - k.1 := by
        unfold singleSwitchVal; simp only [h, and_self, ↓reduceIte]
      rw [hv]; unfold singleSwitchVal
      have h' : 1 ≤ j + 1 - k.1 ∧ j + 1 - k.1 ≤ j := by omega
      simp only [h', and_self, ↓reduceIte]; omega
    · have hv : singleSwitchVal j k.1 = k.1 := by
        unfold singleSwitchVal; simp only [h, ↓reduceIte]
      rw [hv]; exact hv

private lemma singleSwitchPerm_of_mem {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j + 2 ≤ n) {k : Fin n}
    (h : 1 ≤ k.1 ∧ k.1 ≤ j) :
    singleSwitchPerm n j hj2 hjn k = ⟨j + 1 - k.1, by omega⟩ := by
  ext; dsimp only [singleSwitchPerm, Equiv.coe_fn_mk]; unfold singleSwitchVal
  simp only [h, and_self, ↓reduceIte]

private lemma singleSwitchPerm_of_not_mem {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j + 2 ≤ n) {k : Fin n}
    (h : ¬ (1 ≤ k.1 ∧ k.1 ≤ j)) :
    singleSwitchPerm n j hj2 hjn k = k := by
  ext; dsimp only [singleSwitchPerm, Equiv.coe_fn_mk]; unfold singleSwitchVal
  simp only [h, ↓reduceIte]

/-- **Single-Switch Characterization Theorem**:
Switching an alternating rectangle `r` on a Hamilton cycle `cycleEdges c` produces a Hamilton
cycle of `G` if and only if `r.kind = RectType.twisted` (cross-matching `{a-c', b-d}`). -/
theorem single_switch_iff (G : SimpleGraph V) {n : ℕ} [NeZero n] (c : Fin n ≃ V)
    (hR : ∀ i : Fin n, redEdge c i ∈ G.edgeSet) (r : AltRect G c) :
    IsHamiltonCycleEdges G (switchRect c r) ↔ r.kind = .twisted := by
  have hn4 : 4 ≤ n := four_le_of_disj_edges r.hij_disj
  have hn3 : 3 ≤ n := by omega
  -- Reduce by rotation so `r.i = 0`!
  rw [← switchRect_rotateToZero r]
  have hR' : ∀ i : Fin n, redEdge (rotateCycle c r.i) i ∈ G.edgeSet := fun i => by
    have : redEdge (rotateCycle c r.i) i = redEdge c (r.i + i) := by
      simp [redEdge, rotateCycle, add_assoc]
    rw [this]; exact hR (r.i + i)
  let c0 := rotateCycle c r.i
  let r0 := r.rotateToZero
  have hr0_i : r0.i = 0 := rfl
  have hr0_kind : r0.kind = r.kind := rfl
  rw [← hr0_kind]
  have hj_bounds : 2 ≤ r0.j.1 ∧ r0.j.1 + 2 ≤ n := by
    have hlt := r0.j.isLt
    have hne0 : r0.j.1 ≠ 0 := fun h => r0.hij_disj.1 (Fin.ext (by rw [hr0_i, Fin.val_zero, h]))
    have hne1 : r0.j.1 ≠ 1 := fun h => r0.hij_disj.2.1 (Fin.ext (by
      rw [hr0_i, zero_add, fin_val_one (by omega), h]))
    have hne_last : r0.j.1 ≠ n - 1 := fun h => r0.hij_disj.2.2 (Fin.ext (by
      rw [hr0_i, Fin.val_zero, Fin.val_add, h, fin_val_one (by omega)]
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]))
    omega
  constructor
  · -- Necessity: if `r0.kind = .separating`, `{c0 1, ..., c0 j}` is a proper closed component!
    intro hHam
    cases hk : r0.kind
    · rfl
    · exfalso
      let U : Finset V := (univ.filter fun k : Fin n => 1 ≤ k.1 ∧ k.1 ≤ r0.j.1).image c0
      have h1_in : c0 ⟨1, by omega⟩ ∈ U :=
        mem_image.mpr ⟨⟨1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, rfl⟩
      have h0_not : c0 0 ∉ U := by
        intro hmem
        rcases mem_image.mp hmem with ⟨k, hkU, hkEq⟩
        have hk0 : k = 0 := c0.injective hkEq
        have h := (mem_filter.mp hkU).2
        subst hk0; simp at h
      -- Show NO edge in `switchRect c0 r0` crosses between `U` and `Uᶜ`!
      have hno_cross : ∀ u v : V, u ∈ U → s(u, v) ∈ switchRect c0 r0 → v ∈ U := by
        intro u v hu huv
        rcases mem_image.mp hu with ⟨ku, hku, rfl⟩
        rcases (mem_filter.mp hku).2 with ⟨hku1, hku2⟩
        rcases mem_union.mp huv with hred | hblue
        · rcases mem_sdiff.mp hred with ⟨hRmem, hnotDel⟩
          rcases mem_image.mp hRmem with ⟨a, _, haEq⟩
          have ha_ne0 : a ≠ 0 := fun h => hnotDel (by
            simp [AltRect.redEdges, hr0_i, ← haEq, h])
          have ha_nej : a ≠ r0.j := fun h => hnotDel (by
            simp [AltRect.redEdges, ← haEq, h])
          have ha_val_ne0 : a.1 ≠ 0 := fun h => ha_ne0 (Fin.ext h)
          have ha_val_nej : a.1 ≠ r0.j.1 := fun h => ha_nej (Fin.ext h)
          unfold redEdge at haEq
          rcases Sym2.eq_iff.mp haEq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have haku : a = ku := c0.injective h1.symm
            subst haku
            have hv : v = c0 (a + 1) := h2
            have ha1 : a.1 + 1 ≤ r0.j.1 := by omega
            have hsucc : (a + 1).1 = a.1 + 1 := by
              rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hv]
            exact mem_image.mpr ⟨a + 1, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
          · have haku : a + 1 = ku := c0.injective h1.symm
            have hv : v = c0 a := h2
            have ha_lt : a.1 < n - 1 := by
              by_contra hge
              have halast : a.1 = n - 1 := by omega
              have h0 : (a + 1).1 = 0 := by
                rw [Fin.val_add, halast, fin_val_one (by omega)]
                have : n - 1 + 1 = n := by omega
                rw [this, Nat.mod_self]
              rw [haku] at h0; omega
            have ha_succ : (a + 1).1 = a.1 + 1 := by
              rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by omega)]
            have ha_le : a.1 ≤ r0.j.1 := by rw [haku] at ha_succ; omega
            rw [hv]
            exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
        · -- Blue edge in `{s(c0 0, c0 (j+1)), s(c0 1, c0 j)}`!
          simp only [AltRect.blueEdges, AltRect.blue1, AltRect.blue2, hk, RectType.blueEdge1,
            RectType.blueEdge2, hr0_i, mem_insert, mem_singleton] at hblue
          have h1v : (1 : Fin n).val = 1 := fin_val_one (by omega)
          have h1eq : (0 : Fin n) + 1 = ⟨1, by omega⟩ := by
            ext; rw [zero_add, h1v]
          have hj1_val : (r0.j + 1).1 = r0.j.1 + 1 := by
            rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by omega)]
          rcases hblue with hAD | hBC
          · rcases Sym2.eq_iff.mp hAD with ⟨h1, _⟩ | ⟨h1, _⟩
            · have := congrArg Fin.val (c0.injective h1); rw [Fin.val_zero] at this; omega
            · have := congrArg Fin.val (c0.injective h1); rw [hj1_val] at this; omega
          · rcases Sym2.eq_iff.mp hBC with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [h2]; exact mem_image.mpr ⟨r0.j, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
            · rw [h2, h1eq]; exact h1_in
      -- Walk from `c0 1 ∈ U` to `c0 0 ∉ U` yields contradiction!
      rcases hHam.2.1 (c0 ⟨1, by omega⟩) (c0 0) with ⟨w⟩
      have hwalk : ∀ {a b : V} (q : (SimpleGraph.fromEdgeSet (switchRect c0 r0 : Set (Sym2 V))).Walk a b),
          a ∈ U → b ∈ U := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x y z hxy _ ih =>
          intro hx; rw [SimpleGraph.fromEdgeSet_adj] at hxy
          exact ih (hno_cross x y hx hxy.1)
      exact h0_not (hwalk w h1_in)
  · -- Sufficiency: `r0.kind = .twisted` → `switchRect c0 r0 = cycleEdges ((singleSwitchPerm ...) .trans c0)`!
    intro hk
    let σ := singleSwitchPerm n r0.j.1 hj_bounds.1 hj_bounds.2
    let c' : Fin n ≃ V := σ.trans c0
    have h1v : (1 : Fin n).val = 1 := fin_val_one (by omega)
    have h1_eq : (0 : Fin n) + 1 = ⟨1, by omega⟩ := by ext; rw [zero_add, h1v]
    have hj1_eq : r0.j + 1 = ⟨r0.j.1 + 1, by omega⟩ := by
      ext; rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]
    have hcyc_eq : cycleEdges c' = switchRect c0 r0 := by
      ext e
      simp only [cycleEdges, switchRect, AltRect.redEdges, AltRect.blueEdges, AltRect.blue1,
        AltRect.blue2, hk, RectType.blueEdge1, RectType.blueEdge2, hr0_i, mem_image, mem_univ,
        true_and, mem_union, mem_sdiff, mem_insert, mem_singleton, not_or]
      constructor
      · rintro ⟨k, rfl⟩
        unfold redEdge c'
        simp only [Equiv.trans_apply]
        by_cases hk0 : k.1 = 0
        · have hk_eq : k = 0 := Fin.ext hk0
          have hk1_val : (k + 1).1 = 1 := by rw [hk_eq, zero_add, h1v]
          rw [singleSwitchPerm_of_not_mem hj_bounds.1 hj_bounds.2 (by omega),
              singleSwitchPerm_of_mem hj_bounds.1 hj_bounds.2 (by omega)]
          have hjeq : (⟨r0.j.1 + 1 - (k + 1).1, by omega⟩ : Fin n) = r0.j := by
            ext; dsimp only; rw [hk1_val]; omega
          right; left; rw [hjeq, hk_eq]
        · by_cases hkj : k.1 = r0.j.1
          · have hk_eq : k = r0.j := Fin.ext hkj
            have hk1_val : (k + 1).1 = r0.j.1 + 1 := by rw [hk_eq, hj1_eq]
            rw [singleSwitchPerm_of_mem hj_bounds.1 hj_bounds.2 (by omega),
                singleSwitchPerm_of_not_mem hj_bounds.1 hj_bounds.2 (by omega)]
            have h1' : (⟨r0.j.1 + 1 - k.1, by omega⟩ : Fin n) = 0 + 1 := by
              ext; dsimp only; rw [h1_eq]; dsimp only; omega
            right; right; rw [h1', hk_eq]
          · by_cases hmid : 1 ≤ k.1 ∧ k.1 < r0.j.1
            · have hk1_val : (k + 1).1 = k.1 + 1 := by
                rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]
              rw [singleSwitchPerm_of_mem hj_bounds.1 hj_bounds.2 (by omega),
                  singleSwitchPerm_of_mem hj_bounds.1 hj_bounds.2 (by omega)]
              left
              let t : Fin n := ⟨r0.j.1 - k.1, by omega⟩
              have ht1 : t + 1 = ⟨r0.j.1 + 1 - k.1, by omega⟩ := by
                ext; rw [Fin.val_add, h1v]; dsimp only [t]
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have ht0 : (⟨r0.j.1 + 1 - (k + 1).1, by omega⟩ : Fin n) = t := by
                ext; dsimp only [t]; rw [hk1_val]; omega
              rw [← ht1, ht0, Sym2.eq_swap]
              refine ⟨⟨t, rfl⟩, ?_, ?_⟩
              · intro hEq; have := congrArg Fin.val (redEdge_injective hn3 c0 hEq); dsimp [t] at this; omega
              · intro hEq; have := congrArg Fin.val (redEdge_injective hn3 c0 hEq); dsimp [t] at this; omega
            · have hk_ge : r0.j.1 + 1 ≤ k.1 := by omega
              have hk1_cond : ¬ (1 ≤ (k + 1).1 ∧ (k + 1).1 ≤ r0.j.1) := by
                by_cases hlast : k.1 = n - 1
                · have h0 : (k + 1).1 = 0 := by
                    rw [Fin.val_add, hlast, h1v]
                    have : n - 1 + 1 = n := by omega
                    rw [this, Nat.mod_self]
                  omega
                · have hk_lt := k.isLt
                  have h1 : (k + 1).1 = k.1 + 1 := by
                    rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]
                  omega
              rw [singleSwitchPerm_of_not_mem hj_bounds.1 hj_bounds.2 (by omega),
                  singleSwitchPerm_of_not_mem hj_bounds.1 hj_bounds.2 hk1_cond]
              left
              refine ⟨⟨k, rfl⟩, ?_, ?_⟩
              · intro hEq; have := congrArg Fin.val (redEdge_injective hn3 c0 hEq); rw [Fin.val_zero] at this; omega
              · intro hEq; have := congrArg Fin.val (redEdge_injective hn3 c0 hEq); omega
      · rintro (⟨⟨t, rfl⟩, hne0, hnej⟩ | rfl | rfl)
        · have ht0 : t.1 ≠ 0 := fun h => hne0 (congrArg (redEdge c0) (Fin.ext h))
          have htj : t.1 ≠ r0.j.1 := fun h => hnej (congrArg (redEdge c0) (Fin.ext h))
          by_cases hmid : 1 ≤ t.1 ∧ t.1 < r0.j.1
          · let k : Fin n := ⟨r0.j.1 - t.1, by omega⟩
            refine ⟨k, ?_⟩
            unfold redEdge c'; simp only [Equiv.trans_apply]
            have hk_val : k.1 = r0.j.1 - t.1 := rfl
            have hk1_val : (k + 1).1 = r0.j.1 - t.1 + 1 := by
              rw [Fin.val_add, hk_val, h1v, Nat.mod_eq_of_lt (by omega)]
            rw [singleSwitchPerm_of_mem hj_bounds.1 hj_bounds.2 (by omega),
                singleSwitchPerm_of_mem hj_bounds.1 hj_bounds.2 (by omega)]
            have ha : (⟨r0.j.1 + 1 - k.1, by omega⟩ : Fin n) = t + 1 := by
              ext; dsimp only; rw [hk_val, Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]; omega
            have hb : (⟨r0.j.1 + 1 - (k + 1).1, by omega⟩ : Fin n) = t := by
              ext; dsimp only; rw [hk1_val]; omega
            rw [ha, hb, Sym2.eq_swap]
          · refine ⟨t, ?_⟩
            unfold redEdge c'; simp only [Equiv.trans_apply]
            have hcond0 : ¬ (1 ≤ t.1 ∧ t.1 ≤ r0.j.1) := by omega
            have hcond1 : ¬ (1 ≤ (t + 1).1 ∧ (t + 1).1 ≤ r0.j.1) := by
              by_cases hlast : t.1 = n - 1
              · have h0 : (t + 1).1 = 0 := by
                  rw [Fin.val_add, hlast, h1v]
                  have : n - 1 + 1 = n := by omega
                  rw [this, Nat.mod_self]
                omega
              · have h1 : (t + 1).1 = t.1 + 1 := by
                  rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]
                omega
            rw [singleSwitchPerm_of_not_mem hj_bounds.1 hj_bounds.2 hcond0,
                singleSwitchPerm_of_not_mem hj_bounds.1 hj_bounds.2 hcond1]
        · refine ⟨0, ?_⟩
          unfold redEdge c'; simp only [Equiv.trans_apply, zero_add]
          rw [singleSwitchPerm_of_not_mem hj_bounds.1 hj_bounds.2 (by simp),
              singleSwitchPerm_of_mem hj_bounds.1 hj_bounds.2 (by rw [h1v]; omega)]
          have hjeq : (⟨r0.j.1 + 1 - (1 : Fin n).1, by omega⟩ : Fin n) = r0.j := by
            ext; dsimp only; rw [h1v]; omega
          rw [hjeq]
        · refine ⟨r0.j, ?_⟩
          unfold redEdge c'; simp only [Equiv.trans_apply]
          have hj1v : (r0.j + 1).1 = r0.j.1 + 1 := by rw [hj1_eq]
          rw [singleSwitchPerm_of_mem hj_bounds.1 hj_bounds.2 (by omega),
              singleSwitchPerm_of_not_mem hj_bounds.1 hj_bounds.2 (by omega)]
          have h1' : (⟨r0.j.1 + 1 - r0.j.1, by omega⟩ : Fin n) = 0 + 1 := by
            ext; dsimp only; rw [h1_eq]; dsimp only; omega
          rw [h1']
    rw [← hcyc_eq]
    refine isHamiltonCycleEdges_of_cycleOrder G hn3 c' fun k => ?_
    have hk_mem : redEdge c' k ∈ switchRect c0 r0 := hcyc_eq ▸ mem_image_of_mem _ (mem_univ k)
    rcases mem_union.mp hk_mem with hred | hblue
    · rcases mem_image.mp (mem_sdiff.mp hred).1 with ⟨t, _, ht⟩
      rw [← ht]; exact hR' t
    · simp only [AltRect.blueEdges, AltRect.blue1, AltRect.blue2, hk, RectType.blueEdge1,
        RectType.blueEdge2, hr0_i, mem_insert, mem_singleton] at hblue
      rcases hblue with h1 | h2
      · rw [h1]; have := r0.hblue1; rw [hk, hr0_i] at this; exact this
      · rw [h2]; have := r0.hblue2; rw [hk, hr0_i] at this; exact this

/-- A single twisted rectangle switch produces a strictly distinct Hamilton cycle preserving every
edge of `R` outside `r.redEdges`. -/
lemma single_switch_ne_and_preserves (G : SimpleGraph V) {n : ℕ} [NeZero n] (c : Fin n ≃ V)
    (hR : ∀ i : Fin n, redEdge c i ∈ G.edgeSet) (r : AltRect G c) (htw : r.kind = .twisted) :
    IsHamiltonCycleEdges G (switchRect c r) ∧ switchRect c r ≠ cycleEdges c ∧
      (cycleEdges c \ r.redEdges ⊆ switchRect c r) := by
  refine ⟨(single_switch_iff G c hR r).mpr htw, ?_, subset_union_left⟩
  intro hEq
  have hb1 : r.blue1 ∈ switchRect c r := mem_union_right _ (by simp [AltRect.blueEdges])
  rw [hEq] at hb1
  exact r.hblue1_not_R hb1

end SingleSwitch

/-! ### Section 3: Orientation Covariance and Signed-Cycle Criterion -/

section SignedCycle

variable {V : Type*} [DecidableEq V]

/-- A reference-oriented alternating rectangle between intervals `a, b : ι`, with reference sign
`sigma : Bool` (`true` for `+1` = initial-to-initial / terminal-to-terminal, `false` for `-1` =
crossed reference pairing).
Given actual interval orientations `ε : ι → Bool` (`true` = reference agrees with `c`, `false` =
reversed relative to `c`), each directed reference edge `(u, v)` satisfies:
- if `ε k = true`, then `u = c idx` and `v = c (idx + 1)`;
- if `ε k = false`, then `v = c idx` and `u = c (idx + 1)`. -/
structure RefRect (G : SimpleGraph V) {n : ℕ} [NeZero n] (c : Fin n ≃ V) {ι : Type*}
    (ε : ι → Bool) where
  a : ι
  b : ι
  sigma : Bool
  i : Fin n
  j : Fin n
  hij_disj : i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i
  u₁ : V
  v₁ : V
  u₂ : V
  v₂ : V
  hdir₁ : if ε a then u₁ = c i ∧ v₁ = c (i + 1) else v₁ = c i ∧ u₁ = c (i + 1)
  hdir₂ : if ε b then u₂ = c j ∧ v₂ = c (j + 1) else v₂ = c j ∧ u₂ = c (j + 1)
  hblue1 : (if sigma then s(u₁, u₂) else s(u₁, v₂)) ∈ G.edgeSet
  hblue2 : (if sigma then s(v₁, v₂) else s(v₁, u₂)) ∈ G.edgeSet
  hblue1_not_R : (if sigma then s(u₁, u₂) else s(u₁, v₂)) ∉ cycleEdges c
  hblue2_not_R : (if sigma then s(v₁, v₂) else s(v₁, u₂)) ∉ cycleEdges c

/-- Explicit `RectType` from interval orientations `a, b` and reference sign `s`. -/
def RefRect.kindOf (a b s : Bool) : RectType :=
  match a, b, s with
  | true, true, true | false, false, true | true, false, false | false, true, false => .twisted
  | _, _, _ => .separating

/-- **Orientation covariance**: converting a reference-oriented rectangle `r : RefRect G c ε` into
an `AltRect G c` gives `kind = .twisted` if and only if `(ε r.a == ε r.b) = r.sigma` (i.e.,
`ε_a ε_b = σ`). -/
def RefRect.toAltRect {G : SimpleGraph V} {n : ℕ} [NeZero n] {c : Fin n ≃ V} {ι : Type*}
    {ε : ι → Bool} (r : RefRect G c ε) : AltRect G c where
  i := r.i
  j := r.j
  hij_disj := r.hij_disj
  kind := RefRect.kindOf (ε r.a) (ε r.b) r.sigma
  hblue1 := by
    have h1 := r.hdir₁; have h2 := r.hdir₂
    have hb1 := r.hblue1; have hb2 := r.hblue2
    cases hεa : ε r.a <;> cases hεb : ε r.b <;> cases hs : r.sigma <;>
      simp only [hεa, hεb, hs, Bool.false_eq_true, ↓reduceIte, RefRect.kindOf,
        RectType.blueEdge1] at h1 h2 hb1 hb2 ⊢ <;>
      (first | (rw [← h1.1, ← h2.1]; exact hb1)
             | (rw [← h1.1, ← h2.2]; exact hb1)
             | (rw [← h1.1, ← h2.1]; exact hb2)
             | (rw [← h1.1, ← h2.2]; exact hb2))
  hblue2 := by
    have h1 := r.hdir₁; have h2 := r.hdir₂
    have hb1 := r.hblue1; have hb2 := r.hblue2
    cases hεa : ε r.a <;> cases hεb : ε r.b <;> cases hs : r.sigma <;>
      simp only [hεa, hεb, hs, Bool.false_eq_true, ↓reduceIte, RefRect.kindOf,
        RectType.blueEdge2] at h1 h2 hb1 hb2 ⊢ <;>
      (first | (rw [← h1.2, ← h2.1]; exact hb2)
             | (rw [← h1.2, ← h2.2]; exact hb2)
             | (rw [← h1.2, ← h2.1]; exact hb1)
             | (rw [← h1.2, ← h2.2]; exact hb1))
  hblue1_not_R := by
    have h1 := r.hdir₁; have h2 := r.hdir₂
    have hb1 := r.hblue1_not_R; have hb2 := r.hblue2_not_R
    cases hεa : ε r.a <;> cases hεb : ε r.b <;> cases hs : r.sigma <;>
      simp only [hεa, hεb, hs, Bool.false_eq_true, ↓reduceIte, RefRect.kindOf,
        RectType.blueEdge1] at h1 h2 hb1 hb2 ⊢ <;>
      (first | (rw [← h1.1, ← h2.1]; exact hb1)
             | (rw [← h1.1, ← h2.2]; exact hb1)
             | (rw [← h1.1, ← h2.1]; exact hb2)
             | (rw [← h1.1, ← h2.2]; exact hb2))
  hblue2_not_R := by
    have h1 := r.hdir₁; have h2 := r.hdir₂
    have hb1 := r.hblue1_not_R; have hb2 := r.hblue2_not_R
    cases hεa : ε r.a <;> cases hεb : ε r.b <;> cases hs : r.sigma <;>
      simp only [hεa, hεb, hs, Bool.false_eq_true, ↓reduceIte, RefRect.kindOf,
        RectType.blueEdge2] at h1 h2 hb1 hb2 ⊢ <;>
      (first | (rw [← h1.2, ← h2.1]; exact hb2)
             | (rw [← h1.2, ← h2.2]; exact hb2)
             | (rw [← h1.2, ← h2.1]; exact hb1)
             | (rw [← h1.2, ← h2.2]; exact hb1))

lemma RefRect.toAltRect_kind_eq_twisted_iff {G : SimpleGraph V} {n : ℕ} [NeZero n]
    {c : Fin n ≃ V} {ι : Type*} {ε : ι → Bool} (r : RefRect G c ε) :
    r.toAltRect.kind = .twisted ↔ (ε r.a == ε r.b) = r.sigma := by
  dsimp only [RefRect.toAltRect, RefRect.kindOf]
  cases ε r.a <;> cases ε r.b <;> cases r.sigma <;> decide

lemma RefRect.separating_iff_xor {G : SimpleGraph V} {n : ℕ} [NeZero n]
    {c : Fin n ≃ V} {ι : Type*} {ε : ι → Bool} (r : RefRect G c ε) :
    r.toAltRect.kind = .separating ↔ xor (ε r.a) (ε r.b) = r.sigma := by
  dsimp only [RefRect.toAltRect, RefRect.kindOf]
  cases ε r.a <;> cases ε r.b <;> cases r.sigma <;> decide

/-- A finite walk of reference rectangles in the signed rectangle multigraph from `start` to `stop`. -/
inductive RefWalk (G : SimpleGraph V) {n : ℕ} [NeZero n] (c : Fin n ≃ V) {ι : Type*}
    (ε : ι → Bool) : ι → ι → Type _
  | nil (x : ι) : RefWalk G c ε x x
  | cons_fwd {x y z : ι} (r : RefRect G c ε) (ha : r.a = x) (hb : r.b = y)
      (tail : RefWalk G c ε y z) : RefWalk G c ε x z
  | cons_bwd {x y z : ι} (r : RefRect G c ε) (ha : r.a = y) (hb : r.b = x)
      (tail : RefWalk G c ε y z) : RefWalk G c ε x z

/-- XOR of the rectangle signs `r.sigma` along a `RefWalk`.
This equals `true` iff the product `∏ (-σ)` along the walk is `-1`. -/
def RefWalk.signXor {G : SimpleGraph V} {n : ℕ} [NeZero n] {c : Fin n ≃ V} {ι : Type*}
    {ε : ι → Bool} : ∀ {x y : ι}, RefWalk G c ε x y → Bool
  | _, _, .nil _ => false
  | _, _, .cons_fwd r _ _ tail => xor r.sigma tail.signXor
  | _, _, .cons_bwd r _ _ tail => xor r.sigma tail.signXor

/-- Membership of a `RefRect` in a `RefWalk`. -/
def RefWalk.Mem {G : SimpleGraph V} {n : ℕ} [NeZero n] {c : Fin n ≃ V} {ι : Type*}
    {ε : ι → Bool} (r₀ : RefRect G c ε) : ∀ {x y : ι}, RefWalk G c ε x y → Prop
  | _, _, .nil _ => False
  | _, _, .cons_fwd r _ _ tail => r₀ = r ∨ tail.Mem r₀
  | _, _, .cons_bwd r _ _ tail => r₀ = r ∨ tail.Mem r₀

/-- Finite sign-telescope lemma: if every rectangle on a walk from `x` to `y` is separating,
then `walk.signXor = xor (ε x) (ε y)`. -/
lemma RefWalk.signXor_eq_of_all_separating {G : SimpleGraph V} {n : ℕ} [NeZero n]
    {c : Fin n ≃ V} {ι : Type*} {ε : ι → Bool} {x y : ι} (w : RefWalk G c ε x y)
    (hsep : ∀ r, w.Mem r → r.toAltRect.kind = .separating) :
    w.signXor = xor (ε x) (ε y) := by
  induction w with
  | nil x => simp [RefWalk.signXor]
  | @cons_fwd x y z r ha hb tail ih =>
    have hr := (r.separating_iff_xor).mp (hsep r (Or.inl rfl))
    have ht := ih (fun r' hr' => hsep r' (Or.inr hr'))
    simp only [RefWalk.signXor, ← hr, ht, ha, hb]
    cases ε x <;> cases ε y <;> cases ε z <;> rfl
  | @cons_bwd x y z r ha hb tail ih =>
    have hr := (r.separating_iff_xor).mp (hsep r (Or.inl rfl))
    have ht := ih (fun r' hr' => hsep r' (Or.inr hr'))
    simp only [RefWalk.signXor, ← hr, ht, ha, hb]
    cases ε x <;> cases ε y <;> cases ε z <;> rfl

/-- **Signed-Cycle Second Hamilton Cycle Theorem** (valid even when rectangles share vertices!):
If a closed walk `w : RefWalk G c ε x x` in the signed rectangle multigraph has negative sign
product `∏ (-σ) = -1` (i.e., `w.signXor = true`), then some rectangle `r` in `w` switches `R` to a
second Hamilton cycle `H ≠ R` preserving every edge of `R` outside `r.toAltRect.redEdges`. -/
theorem signed_cycle_second_hamilton (G : SimpleGraph V) {n : ℕ} [NeZero n] (c : Fin n ≃ V)
    (hR : ∀ i : Fin n, redEdge c i ∈ G.edgeSet) {ι : Type*} (ε : ι → Bool)
    {x : ι} (w : RefWalk G c ε x x) (hneg : w.signXor = true) :
    ∃ r : RefRect G c ε, w.Mem r ∧
      IsHamiltonCycleEdges G (switchRect c r.toAltRect) ∧
      switchRect c r.toAltRect ≠ cycleEdges c ∧
      (cycleEdges c \ r.toAltRect.redEdges ⊆ switchRect c r.toAltRect) := by
  have hex : ∃ r : RefRect G c ε, w.Mem r ∧ r.toAltRect.kind = .twisted := by
    by_contra hno
    push Not at hno
    have hsep : ∀ r, w.Mem r → r.toAltRect.kind = .separating := fun r hr => by
      cases hk : r.toAltRect.kind
      · exact absurd hk (hno r hr)
      · rfl
    have htel := w.signXor_eq_of_all_separating hsep
    rw [hneg, Bool.xor_self] at htel
    exact nomatch htel
  obtain ⟨r, hrw, htw⟩ := hex
  obtain ⟨hHam, hne, hpres⟩ := single_switch_ne_and_preserves G c hR r.toAltRect htw
  exact ⟨r, hrw, hHam, hne, hpres⟩

/-- Corollary: two opposite-sign rectangles between the same pair of intervals `(a, b)` ALWAYS
force a second Hamilton cycle (even if they share vertices!). -/
theorem opposite_sign_pair_second_hamilton (G : SimpleGraph V) {n : ℕ} [NeZero n] (c : Fin n ≃ V)
    (hR : ∀ i : Fin n, redEdge c i ∈ G.edgeSet) {ι : Type*} (ε : ι → Bool)
    (r₁ r₂ : RefRect G c ε) (ha : r₁.a = r₂.a) (hb : r₁.b = r₂.b) (hopp : r₁.sigma ≠ r₂.sigma) :
    ∃ r : RefRect G c ε, (r = r₁ ∨ r = r₂) ∧
      IsHamiltonCycleEdges G (switchRect c r.toAltRect) ∧
      switchRect c r.toAltRect ≠ cycleEdges c ∧
      (cycleEdges c \ r.toAltRect.redEdges ⊆ switchRect c r.toAltRect) := by
  let w : RefWalk G c ε r₁.a r₁.a :=
    .cons_fwd r₁ rfl rfl (.cons_bwd r₂ ha.symm hb.symm (.nil r₁.a))
  have hneg : w.signXor = true := by
    simp only [w, RefWalk.signXor, Bool.xor_false]
    cases h1 : r₁.sigma <;> cases h2 : r₂.sigma
    · exact absurd (h1.trans h2.symm) hopp
    · rfl
    · rfl
    · exact absurd (h1.trans h2.symm) hopp
  obtain ⟨r, hrw, hHam, hne, hpres⟩ := signed_cycle_second_hamilton G c hR ε w hneg
  refine ⟨r, ?_, hHam, hne, hpres⟩
  rcases hrw with rfl | (rfl | hfalse)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact nomatch hfalse

end SignedCycle

/-! ### Section 4: Double-Switch Interlacement, Order Correlation, and Complete-6-Pair Subclass -/

section DoubleSwitch

variable {V : Type*} [DecidableEq V]

/-- Cyclic interlacement of two unordered pairs `{i₁, j₁}` and `{i₂, j₂}` on `Fin n`:
all four indices are pairwise distinct, and `i₂` and `j₂` lie on opposite open arcs between
`i₁` and `j₁` around the cycle. -/
def Interlaces {n : ℕ} [NeZero n] (i₁ j₁ i₂ j₂ : Fin n) : Prop :=
  i₁ ≠ j₁ ∧ i₂ ≠ j₂ ∧ i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
    ¬ (((i₂ - i₁).val < (j₁ - i₁).val) ↔ ((j₂ - i₁).val < (j₁ - i₁).val))

lemma interlaces_symm_pair2 {n : ℕ} [NeZero n] {i₁ j₁ i₂ j₂ : Fin n}
    (h : Interlaces i₁ j₁ i₂ j₂) : Interlaces i₁ j₁ j₂ i₂ := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1, h2.symm, h4, h3, h6, h5, fun hiff => h7 hiff.symm⟩

lemma interlaces_shift {n : ℕ} [NeZero n] (r : Fin n) {i₁ j₁ i₂ j₂ : Fin n} :
    Interlaces (i₁ - r) (j₁ - r) (i₂ - r) (j₂ - r) ↔ Interlaces i₁ j₁ i₂ j₂ := by
  unfold Interlaces
  have hsub : ∀ a b : Fin n, (a - r) - (b - r) = a - b := fun a b => by abel
  have hne : ∀ a b : Fin n, a - r ≠ b - r ↔ a ≠ b := fun a b =>
    ⟨fun h hEq => h (hEq ▸ rfl), fun h hEq => h (sub_left_inj.mp hEq)⟩
  simp only [hsub, hne]

/-- Two alternating rectangles on `c` are vertex-disjoint iff their four red-edge endpoint sets
`{i, i+1, j, j+1}` are disjoint in `Fin n`. -/
def VertexDisjoint {G : SimpleGraph V} {n : ℕ} [NeZero n] {c : Fin n ≃ V}
    (r₁ r₂ : AltRect G c) : Prop :=
  Disjoint ({r₁.i, r₁.i + 1, r₁.j, r₁.j + 1} : Finset (Fin n))
    ({r₂.i, r₂.i + 1, r₂.j, r₂.j + 1} : Finset (Fin n))

/-- Simultaneous switch of a finite set `Q` of alternating rectangles on `c`. -/
def multiSwitch {G : SimpleGraph V} {n : ℕ} [NeZero n] (c : Fin n ≃ V)
    (Q : Finset (AltRect G c)) : Finset (Sym2 V) :=
  (cycleEdges c \ Q.biUnion AltRect.redEdges) ∪ Q.biUnion AltRect.blueEdges

/-- Nat-level forward map of `doubleSwitchPerm`. -/
def doubleSwitchVal (n i₂ j₁ j₂ k : ℕ) : ℕ :=
  if k < j₂ - j₁ then j₁ + 1 + k
  else if k < j₂ - i₂ then i₂ + 1 + (k - (j₂ - j₁))
  else if k < j₂ then 1 + (k - (j₂ - i₂))
  else if k < n - 1 then k + 1
  else 0

/-- Nat-level inverse map of `doubleSwitchPerm`. -/
def doubleSwitchInvVal (n i₂ j₁ j₂ x : ℕ) : ℕ :=
  if x = 0 then n - 1
  else if x ≤ i₂ then j₂ - i₂ + (x - 1)
  else if x ≤ j₁ then j₂ - j₁ + (x - (i₂ + 1))
  else if x ≤ j₂ then x - (j₁ + 1)
  else x - 1

/-- Explicit 5-piece cyclic permutation on `Fin n` realizing the simultaneous switch of two
vertex-disjoint interlacing separating rectangles at `(0, j₁)` and `(i₂, j₂)` with
`2 ≤ i₂`, `i₂ + 2 ≤ j₁`, `j₁ + 2 ≤ j₂`, `j₂ + 2 ≤ n`.
Block order: `[j₁+1..j₂] → [i₂+1..j₁] → [1..i₂] → [j₂+1..n-1] → [0]`. -/
def doubleSwitchPerm (n i₂ j₁ j₂ : ℕ)
    (hi2 : 2 ≤ i₂) (hj1 : i₂ + 2 ≤ j₁) (hj2 : j₁ + 2 ≤ j₂) (hn : j₂ + 2 ≤ n) :
    Fin n ≃ Fin n where
  toFun k := ⟨doubleSwitchVal n i₂ j₁ j₂ k.1, by
    have hk := k.isLt; unfold doubleSwitchVal; split_ifs <;> omega⟩
  invFun x := ⟨doubleSwitchInvVal n i₂ j₁ j₂ x.1, by
    have hx := x.isLt; unfold doubleSwitchInvVal; split_ifs <;> omega⟩
  left_inv k := by
    have hk := k.isLt
    ext; dsimp only
    by_cases h1 : k.1 < j₂ - j₁
    · have hv : doubleSwitchVal n i₂ j₁ j₂ k.1 = j₁ + 1 + k.1 := by
        unfold doubleSwitchVal; simp only [h1, ↓reduceIte]
      rw [hv]; unfold doubleSwitchInvVal; split_ifs <;> omega
    · by_cases h2 : k.1 < j₂ - i₂
      · have hv : doubleSwitchVal n i₂ j₁ j₂ k.1 = i₂ + 1 + (k.1 - (j₂ - j₁)) := by
          unfold doubleSwitchVal; simp only [h1, h2, ↓reduceIte]
        rw [hv]; unfold doubleSwitchInvVal; split_ifs <;> omega
      · by_cases h3 : k.1 < j₂
        · have hv : doubleSwitchVal n i₂ j₁ j₂ k.1 = 1 + (k.1 - (j₂ - i₂)) := by
            unfold doubleSwitchVal; simp only [h1, h2, h3, ↓reduceIte]
          rw [hv]; unfold doubleSwitchInvVal; split_ifs <;> omega
        · by_cases h4 : k.1 < n - 1
          · have hv : doubleSwitchVal n i₂ j₁ j₂ k.1 = k.1 + 1 := by
              unfold doubleSwitchVal; simp only [h1, h2, h3, h4, ↓reduceIte]
            rw [hv]; unfold doubleSwitchInvVal
            have hn0 : ¬ (k.1 + 1 = 0) := by omega
            have hni2 : ¬ (k.1 + 1 ≤ i₂) := by omega
            have hnj1 : ¬ (k.1 + 1 ≤ j₁) := by omega
            have hnj2 : ¬ (k.1 + 1 ≤ j₂) := by omega
            simp only [hn0, hni2, hnj1, hnj2, ↓reduceIte]; omega
          · have hv : doubleSwitchVal n i₂ j₁ j₂ k.1 = 0 := by
              unfold doubleSwitchVal; simp only [h1, h2, h3, h4, ↓reduceIte]
            rw [hv]; unfold doubleSwitchInvVal
            simp only [↓reduceIte]; omega
  right_inv x := by
    have hx := x.isLt
    ext; dsimp only
    by_cases h0 : x.1 = 0
    · have hv : doubleSwitchInvVal n i₂ j₁ j₂ x.1 = n - 1 := by
        unfold doubleSwitchInvVal; simp only [h0, ↓reduceIte]
      rw [hv]; unfold doubleSwitchVal; split_ifs <;> omega
    · by_cases h1 : x.1 ≤ i₂
      · have hv : doubleSwitchInvVal n i₂ j₁ j₂ x.1 = j₂ - i₂ + (x.1 - 1) := by
          unfold doubleSwitchInvVal; simp only [h0, h1, ↓reduceIte]
        rw [hv]; unfold doubleSwitchVal; split_ifs <;> omega
      · by_cases h2 : x.1 ≤ j₁
        · have hv : doubleSwitchInvVal n i₂ j₁ j₂ x.1 = j₂ - j₁ + (x.1 - (i₂ + 1)) := by
            unfold doubleSwitchInvVal; simp only [h0, h1, h2, ↓reduceIte]
          rw [hv]; unfold doubleSwitchVal; split_ifs <;> omega
        · by_cases h3 : x.1 ≤ j₂
          · have hv : doubleSwitchInvVal n i₂ j₁ j₂ x.1 = x.1 - (j₁ + 1) := by
              unfold doubleSwitchInvVal; simp only [h0, h1, h2, h3, ↓reduceIte]
            rw [hv]; unfold doubleSwitchVal; split_ifs <;> omega
          · have hv : doubleSwitchInvVal n i₂ j₁ j₂ x.1 = x.1 - 1 := by
              unfold doubleSwitchInvVal; simp only [h0, h1, h2, h3, ↓reduceIte]
            rw [hv]; unfold doubleSwitchVal; split_ifs <;> omega

private lemma doubleSwitchPerm_p1 {n i₂ j₁ j₂ : ℕ}
    (hi2 : 2 ≤ i₂) (hj1 : i₂ + 2 ≤ j₁) (hj2 : j₁ + 2 ≤ j₂) (hn : j₂ + 2 ≤ n)
    {k : Fin n} (h1 : k.1 < j₂ - j₁) :
    doubleSwitchPerm n i₂ j₁ j₂ hi2 hj1 hj2 hn k = ⟨j₁ + 1 + k.1, by omega⟩ := by
  ext; dsimp only [doubleSwitchPerm, Equiv.coe_fn_mk]; unfold doubleSwitchVal
  simp only [h1, ↓reduceIte]

private lemma doubleSwitchPerm_p2 {n i₂ j₁ j₂ : ℕ}
    (hi2 : 2 ≤ i₂) (hj1 : i₂ + 2 ≤ j₁) (hj2 : j₁ + 2 ≤ j₂) (hn : j₂ + 2 ≤ n)
    {k : Fin n} (h1 : ¬ k.1 < j₂ - j₁) (h2 : k.1 < j₂ - i₂) :
    doubleSwitchPerm n i₂ j₁ j₂ hi2 hj1 hj2 hn k = ⟨i₂ + 1 + (k.1 - (j₂ - j₁)), by omega⟩ := by
  ext; dsimp only [doubleSwitchPerm, Equiv.coe_fn_mk]; unfold doubleSwitchVal
  simp only [h1, h2, ↓reduceIte]

private lemma doubleSwitchPerm_p3 {n i₂ j₁ j₂ : ℕ}
    (hi2 : 2 ≤ i₂) (hj1 : i₂ + 2 ≤ j₁) (hj2 : j₁ + 2 ≤ j₂) (hn : j₂ + 2 ≤ n)
    {k : Fin n} (h1 : ¬ k.1 < j₂ - j₁) (h2 : ¬ k.1 < j₂ - i₂) (h3 : k.1 < j₂) :
    doubleSwitchPerm n i₂ j₁ j₂ hi2 hj1 hj2 hn k = ⟨1 + (k.1 - (j₂ - i₂)), by omega⟩ := by
  ext; dsimp only [doubleSwitchPerm, Equiv.coe_fn_mk]; unfold doubleSwitchVal
  simp only [h1, h2, h3, ↓reduceIte]

private lemma doubleSwitchPerm_p4 {n i₂ j₁ j₂ : ℕ}
    (hi2 : 2 ≤ i₂) (hj1 : i₂ + 2 ≤ j₁) (hj2 : j₁ + 2 ≤ j₂) (hn : j₂ + 2 ≤ n)
    {k : Fin n} (h1 : ¬ k.1 < j₂ - j₁) (h2 : ¬ k.1 < j₂ - i₂) (h3 : ¬ k.1 < j₂) (h4 : k.1 < n - 1) :
    doubleSwitchPerm n i₂ j₁ j₂ hi2 hj1 hj2 hn k = ⟨k.1 + 1, by omega⟩ := by
  ext; dsimp only [doubleSwitchPerm, Equiv.coe_fn_mk]; unfold doubleSwitchVal
  simp only [h1, h2, h3, h4, ↓reduceIte]

private lemma doubleSwitchPerm_p5 {n i₂ j₁ j₂ : ℕ}
    (hi2 : 2 ≤ i₂) (hj1 : i₂ + 2 ≤ j₁) (hj2 : j₁ + 2 ≤ j₂) (hn : j₂ + 2 ≤ n)
    {k : Fin n} (h4 : ¬ k.1 < n - 1) :
    doubleSwitchPerm n i₂ j₁ j₂ hi2 hj1 hj2 hn k = ⟨0, by omega⟩ := by
  ext; dsimp only [doubleSwitchPerm, Equiv.coe_fn_mk]; unfold doubleSwitchVal
  have h1 : ¬ k.1 < j₂ - j₁ := by omega
  have h2 : ¬ k.1 < j₂ - i₂ := by omega
  have h3 : ¬ k.1 < j₂ := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

/-- **Double-Switch Interlacement Theorem**:
Given two vertex-disjoint interlacing alternating rectangles `r₁, r₂` on `(G, c)`:
- if `r₁.kind = .twisted`, switching `r₁` gives a second Hamilton cycle;
- if `r₂.kind = .twisted`, switching `r₂` gives a second Hamilton cycle;
- if both are separating, switching `{r₁, r₂}` simultaneously gives a second Hamilton cycle
  `multiSwitch c {r₁, r₂} ≠ cycleEdges c` preserving `cycleEdges c \ (r₁.redEdges ∪ r₂.redEdges)`! -/
theorem double_switch_interlacing_hamilton (G : SimpleGraph V) {n : ℕ} [NeZero n] (c : Fin n ≃ V)
    (hR : ∀ i : Fin n, redEdge c i ∈ G.edgeSet)
    (r₁ r₂ : AltRect G c) (hvd : VertexDisjoint r₁ r₂)
    (hint : Interlaces r₁.i r₁.j r₂.i r₂.j)
    (hsep₁ : r₁.kind = .separating) (hsep₂ : r₂.kind = .separating) :
    IsHamiltonCycleEdges G (multiSwitch c {r₁, r₂}) ∧
      multiSwitch c {r₁, r₂} ≠ cycleEdges c ∧
      (cycleEdges c \ (r₁.redEdges ∪ r₂.redEdges) ⊆ multiSwitch c {r₁, r₂}) := by
  -- Rotate `c` by `r₁.i`, and swap `(r₂.i, r₂.j)` if needed so `0 < i₂ < j₁ < j₂ < n`!
  let c0 := rotateCycle c r₁.i
  have hR0 : ∀ k : Fin n, redEdge c0 k ∈ G.edgeSet := fun k => by
    have : redEdge c0 k = redEdge c (r₁.i + k) := by simp [redEdge, c0, rotateCycle, add_assoc]
    rw [this]; exact hR (r₁.i + k)
  let j₁ : Fin n := r₁.j - r₁.i
  let a₂ : Fin n := r₂.i - r₁.i
  let b₂ : Fin n := r₂.j - r₁.i
  have hint0 : Interlaces (0 : Fin n) j₁ a₂ b₂ := by
    have := (interlaces_shift r₁.i).mpr hint
    simpa [j₁, a₂, b₂] using this
  -- Determine canonical ordered `(i₂, j₂)` with `0 < i₂.1 < j₁.1 < j₂.1 < n`.
  have hord_ex : ∃ (i₂ j₂ : Fin n),
      ((i₂ = a₂ ∧ j₂ = b₂) ∨ (i₂ = b₂ ∧ j₂ = a₂)) ∧
      2 ≤ i₂.1 ∧ i₂.1 + 2 ≤ j₁.1 ∧ j₁.1 + 2 ≤ j₂.1 ∧ j₂.1 + 2 ≤ n := by
    have hvd0 : ∀ x ∈ ({(0 : Fin n), 1, j₁, j₁ + 1} : Finset (Fin n)),
        ∀ y ∈ ({a₂, a₂ + 1, b₂, b₂ + 1} : Finset (Fin n)), x ≠ y := by
      intro x hx y hy hEq
      have hx' : r₁.i + x ∈ ({r₁.i, r₁.i + 1, r₁.j, r₁.j + 1} : Finset (Fin n)) := by
        simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · left; abel
        · right; left; rfl
        · right; right; left; simp [j₁]
        · right; right; right; simp [j₁]; abel
      have hy' : r₁.i + y ∈ ({r₂.i, r₂.i + 1, r₂.j, r₂.j + 1} : Finset (Fin n)) := by
        simp only [mem_insert, mem_singleton] at hy ⊢
        rcases hy with rfl | rfl | rfl | rfl
        · left; simp [a₂]
        · right; left; simp [a₂]; abel
        · right; right; left; simp [b₂]
        · right; right; right; simp [b₂]; abel
      exact Finset.disjoint_left.mp hvd hx' (hEq ▸ hy')
    have hpair_gap : ∀ u v : Fin n, u ∈ ({0, j₁, a₂, b₂} : Finset (Fin n)) →
        v ∈ ({0, j₁, a₂, b₂} : Finset (Fin n)) → u ≠ v → u + 1 ≠ v := by
      intro u v hu hv huv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      · exact fun h => r₁.hij_disj.2.1 (by
          have := congrArg (r₁.i + ·) h; simpa [j₁] using this)
      · rw [zero_add]; exact hvd0 1 (by simp) a₂ (by simp)
      · rw [zero_add]; exact hvd0 1 (by simp) b₂ (by simp)
      · exact fun h => r₁.hij_disj.2.2 (by
          have := congrArg (r₁.i + ·) h
          have hL : r₁.i + (j₁ + 1) = r₁.j + 1 := by simp [j₁]; abel
          rw [hL, add_zero] at this; exact this)
      · exact hvd0 (j₁ + 1) (by simp) a₂ (by simp)
      · exact hvd0 (j₁ + 1) (by simp) b₂ (by simp)
      · exact fun h => hvd0 0 (by simp) (a₂ + 1) (by simp) h.symm
      · exact fun h => hvd0 j₁ (by simp) (a₂ + 1) (by simp) h.symm
      · exact fun h => r₂.hij_disj.2.1 (by
          have := congrArg (r₁.i + ·) h
          have hL : r₁.i + (a₂ + 1) = r₂.i + 1 := by simp [a₂]; abel
          rw [hL] at this; simpa [b₂] using this)
      · exact fun h => hvd0 0 (by simp) (b₂ + 1) (by simp) h.symm
      · exact fun h => hvd0 j₁ (by simp) (b₂ + 1) (by simp) h.symm
      · exact fun h => r₂.hij_disj.2.2 (by
          have := congrArg (r₁.i + ·) h
          have hL : r₁.i + (b₂ + 1) = r₂.j + 1 := by simp [b₂]; abel
          rw [hL] at this; simpa [a₂] using this)
    have hn4 : 4 ≤ n := four_le_of_disj_edges r₁.hij_disj
    have hgap_nat : ∀ u v : Fin n, u ∈ ({0, j₁, a₂, b₂} : Finset (Fin n)) →
        v ∈ ({0, j₁, a₂, b₂} : Finset (Fin n)) → u.1 < v.1 → u.1 + 2 ≤ v.1 := by
      intro u v hu hv hlt
      have hne : u ≠ v := fun h => by rw [h] at hlt; omega
      have hne1 : u + 1 ≠ v := hpair_gap u v hu hv hne
      have hu1_val : (u + 1).1 = u.1 + 1 := by
        rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by omega)]
      have : u.1 + 1 ≠ v.1 := fun h => hne1 (Fin.ext (hu1_val.trans h))
      omega
    have hwrap_nat : ∀ u : Fin n, u ∈ ({0, j₁, a₂, b₂} : Finset (Fin n)) → u ≠ 0 → u.1 + 2 ≤ n := by
      intro u hu hne0
      have hne1 : u + 1 ≠ 0 := hpair_gap u 0 hu (by simp) hne0
      have hne_last : u.1 ≠ n - 1 := fun h => hne1 (Fin.ext (by
        rw [Fin.val_add, h, fin_val_one (by omega), Fin.val_zero]
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]))
      omega
    rcases hint0 with ⟨h0j, hab, h0a, h0b, hja, hjb, hxor⟩
    simp only [sub_zero] at hxor
    by_cases ha : a₂.1 < j₁.1
    · have hb : ¬ b₂.1 < j₁.1 := fun h => hxor (iff_of_true ha h)
      have ha0 : 0 < a₂.1 := Nat.pos_of_ne_zero fun h => h0a (Fin.ext h.symm)
      have hjb_lt : j₁.1 < b₂.1 := by
        have : j₁.1 ≠ b₂.1 := fun h => hjb (Fin.ext h)
        omega
      exact ⟨a₂, b₂, Or.inl ⟨rfl, rfl⟩,
        hgap_nat 0 a₂ (by simp) (by simp) ha0,
        hgap_nat a₂ j₁ (by simp) (by simp) ha,
        hgap_nat j₁ b₂ (by simp) (by simp) hjb_lt,
        hwrap_nat b₂ (by simp) h0b.symm⟩
    · have hb : b₂.1 < j₁.1 := by
        by_contra hnb; exact hxor (iff_of_false ha hnb)
      have hb0 : 0 < b₂.1 := Nat.pos_of_ne_zero fun h => h0b (Fin.ext h.symm)
      have hja_lt : j₁.1 < a₂.1 := by
        have : j₁.1 ≠ a₂.1 := fun h => hja (Fin.ext h)
        omega
      exact ⟨b₂, a₂, Or.inr ⟨rfl, rfl⟩,
        hgap_nat 0 b₂ (by simp) (by simp) hb0,
        hgap_nat b₂ j₁ (by simp) (by simp) hb,
        hgap_nat j₁ a₂ (by simp) (by simp) hja_lt,
        hwrap_nat a₂ (by simp) h0a.symm⟩
  obtain ⟨i₂, j₂, hcases2, hi2, hj1, hj2, hjn⟩ := hord_ex
  have hn3 : 3 ≤ n := by omega
  let σ := doubleSwitchPerm n i₂.1 j₁.1 j₂.1 hi2 hj1 hj2 hjn
  let c' : Fin n ≃ V := σ.trans c0
  -- Identify the 4 removed red edges and 4 inserted blue edges in terms of `c0, 0, j₁, i₂, j₂`!
  have hred_eq : ({r₁, r₂} : Finset (AltRect G c)).biUnion AltRect.redEdges =
      {redEdge c0 0, redEdge c0 j₁, redEdge c0 i₂, redEdge c0 j₂} := by
    have hr1i : redEdge c r₁.i = redEdge c0 0 := by simp [redEdge, c0, rotateCycle]
    have hr1j : redEdge c r₁.j = redEdge c0 j₁ := by
      simp only [redEdge, c0, rotateCycle, Equiv.trans_apply, Equiv.coe_addLeft, j₁]
      congr 1; · simp
      · congr 1; abel
    have hr2i : redEdge c r₂.i = redEdge c0 a₂ := by
      simp only [redEdge, c0, rotateCycle, Equiv.trans_apply, Equiv.coe_addLeft, a₂]
      congr 1; · simp
      · congr 1; abel
    have hr2j : redEdge c r₂.j = redEdge c0 b₂ := by
      simp only [redEdge, c0, rotateCycle, Equiv.trans_apply, Equiv.coe_addLeft, b₂]
      congr 1; · simp
      · congr 1; abel
    ext e
    simp only [mem_biUnion, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
      AltRect.redEdges, hr1i, hr1j, hr2i, hr2j]
    rcases hcases2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hblue_eq : ({r₁, r₂} : Finset (AltRect G c)).biUnion AltRect.blueEdges =
      {s(c0 0, c0 (j₁ + 1)), s(c0 1, c0 j₁), s(c0 i₂, c0 (j₂ + 1)), s(c0 (i₂ + 1), c0 j₂)} := by
    have h0 : c r₁.i = c0 0 := by simp [c0, rotateCycle]
    have h1 : c (r₁.i + 1) = c0 1 := by simp [c0, rotateCycle]
    have hj1' : c r₁.j = c0 j₁ := by simp [c0, rotateCycle, j₁]
    have hj1s : c (r₁.j + 1) = c0 (j₁ + 1) := by
      simp only [c0, rotateCycle, Equiv.trans_apply, Equiv.coe_addLeft, j₁]; congr 1; abel
    have ha2' : c r₂.i = c0 a₂ := by simp [c0, rotateCycle, a₂]
    have ha2s : c (r₂.i + 1) = c0 (a₂ + 1) := by
      simp only [c0, rotateCycle, Equiv.trans_apply, Equiv.coe_addLeft, a₂]; congr 1; abel
    have hb2' : c r₂.j = c0 b₂ := by simp [c0, rotateCycle, b₂]
    have hb2s : c (r₂.j + 1) = c0 (b₂ + 1) := by
      simp only [c0, rotateCycle, Equiv.trans_apply, Equiv.coe_addLeft, b₂]; congr 1; abel
    ext e
    simp only [mem_biUnion, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
      AltRect.blueEdges, AltRect.blue1, AltRect.blue2, hsep₁, hsep₂,
      RectType.blueEdge1, RectType.blueEdge2,
      h0, h1, hj1', hj1s, ha2', ha2s, hb2', hb2s]
    rcases hcases2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · tauto
    · simp only [Sym2.eq_swap (a := c0 a₂), Sym2.eq_swap (a := c0 (a₂ + 1))]; tauto
  have h1_val : (1 : Fin n).1 = 1 := fin_val_one (by omega)
  have hi2s_eq : i₂ + 1 = ⟨i₂.1 + 1, by omega⟩ := by
    ext; rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
  have hj1s_eq : j₁ + 1 = ⟨j₁.1 + 1, by omega⟩ := by
    ext; rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
  have hj2s_eq : j₂ + 1 = ⟨j₂.1 + 1, by omega⟩ := by
    ext; rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
  -- Prove `cycleEdges c' = multiSwitch c {r₁, r₂}`!
  have hcyc_eq : cycleEdges c' = multiSwitch c {r₁, r₂} := by
    unfold multiSwitch
    rw [← cycleEdges_rotate c r₁.i, hred_eq, hblue_eq]
    change cycleEdges c' = (cycleEdges c0 \ _) ∪ _
    ext e
    simp only [cycleEdges, mem_image, mem_univ, true_and, mem_union, mem_sdiff,
      mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨k, rfl⟩
      unfold redEdge c'
      simp only [Equiv.trans_apply]
      have hk_lt := k.isLt
      by_cases hlast : k.1 = n - 1
      · have hk1 : (k + 1).1 = 0 := by
          rw [Fin.val_add, hlast, h1_val]; have : n - 1 + 1 = n := by omega
          rw [this, Nat.mod_self]
        rw [doubleSwitchPerm_p5 hi2 hj1 hj2 hjn (by omega),
            doubleSwitchPerm_p1 hi2 hj1 hj2 hjn (by omega)]
        right; left
        have h0' : (⟨0, by omega⟩ : Fin n) = 0 := rfl
        have hj1' : (⟨j₁.1 + 1 + (k + 1).1, by omega⟩ : Fin n) = j₁ + 1 := by
          ext; dsimp only; rw [hk1, hj1s_eq]
        rw [h0', hj1']
      · have hk1 : (k + 1).1 = k.1 + 1 := by
          rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
        by_cases hb1 : k.1 + 1 = j₂.1 - j₁.1
        · rw [doubleSwitchPerm_p1 hi2 hj1 hj2 hjn (by omega),
              doubleSwitchPerm_p2 hi2 hj1 hj2 hjn (by omega) (by omega)]
          right; right; right; right
          have ha : (⟨j₁.1 + 1 + k.1, by omega⟩ : Fin n) = j₂ := by ext; dsimp only; omega
          have hb : (⟨i₂.1 + 1 + ((k + 1).1 - (j₂.1 - j₁.1)), by omega⟩ : Fin n) = i₂ + 1 := by
            ext; dsimp only; rw [hk1, hi2s_eq]; dsimp only; omega
          rw [ha, hb, Sym2.eq_swap]
        · by_cases hb2 : k.1 + 1 = j₂.1 - i₂.1
          · rw [doubleSwitchPerm_p2 hi2 hj1 hj2 hjn (by omega) (by omega),
                doubleSwitchPerm_p3 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega)]
            right; right; left
            have ha : (⟨i₂.1 + 1 + (k.1 - (j₂.1 - j₁.1)), by omega⟩ : Fin n) = j₁ := by ext; dsimp only; omega
            have hb : (⟨1 + ((k + 1).1 - (j₂.1 - i₂.1)), by omega⟩ : Fin n) = 1 := by
              ext; dsimp only; rw [hk1, h1_val]; omega
            rw [ha, hb, Sym2.eq_swap]
          · by_cases hb3 : k.1 + 1 = j₂.1
            · rw [doubleSwitchPerm_p3 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega),
                  doubleSwitchPerm_p4 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega) (by omega)]
              right; right; right; left
              have ha : (⟨1 + (k.1 - (j₂.1 - i₂.1)), by omega⟩ : Fin n) = i₂ := by ext; dsimp only; omega
              have hb : (⟨(k + 1).1 + 1, by omega⟩ : Fin n) = j₂ + 1 := by
                ext; dsimp only; rw [hk1, hj2s_eq]; dsimp only; omega
              rw [ha, hb]
            · left
              by_cases hp1 : k.1 < j₂.1 - j₁.1
              · rw [doubleSwitchPerm_p1 hi2 hj1 hj2 hjn hp1,
                    doubleSwitchPerm_p1 hi2 hj1 hj2 hjn (by omega)]
                let t : Fin n := ⟨j₁.1 + 1 + k.1, by omega⟩
                have ht1 : t + 1 = ⟨j₁.1 + 1 + (k + 1).1, by omega⟩ := by
                  ext; dsimp only [t]; rw [Fin.val_add, h1_val, hk1]
                  dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
                rw [← ht1]
                refine ⟨⟨t, rfl⟩,
                  fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                  fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                  fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                  fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega⟩
              · by_cases hp2 : k.1 < j₂.1 - i₂.1
                · rw [doubleSwitchPerm_p2 hi2 hj1 hj2 hjn hp1 hp2,
                      doubleSwitchPerm_p2 hi2 hj1 hj2 hjn (by omega) (by omega)]
                  let t : Fin n := ⟨i₂.1 + 1 + (k.1 - (j₂.1 - j₁.1)), by omega⟩
                  have ht1 : t + 1 = ⟨i₂.1 + 1 + ((k + 1).1 - (j₂.1 - j₁.1)), by omega⟩ := by
                    ext; dsimp only [t]; rw [Fin.val_add, h1_val, hk1]
                    dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
                  rw [← ht1]
                  refine ⟨⟨t, rfl⟩,
                    fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                    fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                    fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                    fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega⟩
                · by_cases hp3 : k.1 < j₂.1
                  · rw [doubleSwitchPerm_p3 hi2 hj1 hj2 hjn hp1 hp2 hp3,
                        doubleSwitchPerm_p3 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega)]
                    let t : Fin n := ⟨1 + (k.1 - (j₂.1 - i₂.1)), by omega⟩
                    have ht1 : t + 1 = ⟨1 + ((k + 1).1 - (j₂.1 - i₂.1)), by omega⟩ := by
                      ext; dsimp only [t]; rw [Fin.val_add, h1_val, hk1]
                      dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
                    rw [← ht1]
                    refine ⟨⟨t, rfl⟩,
                      fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                      fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                      fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                      fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega⟩
                  · by_cases hpen : k.1 + 1 < n - 1
                    · rw [doubleSwitchPerm_p4 hi2 hj1 hj2 hjn hp1 hp2 hp3 (by omega),
                          doubleSwitchPerm_p4 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega) (by omega)]
                      let t : Fin n := ⟨k.1 + 1, by omega⟩
                      have ht1 : t + 1 = ⟨(k + 1).1 + 1, by omega⟩ := by
                        ext; dsimp only [t]; rw [Fin.val_add, h1_val, hk1]
                        dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                      rw [← ht1]
                      refine ⟨⟨t, rfl⟩,
                        fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                        fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                        fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                        fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega⟩
                    · rw [doubleSwitchPerm_p4 hi2 hj1 hj2 hjn hp1 hp2 hp3 (by omega),
                          doubleSwitchPerm_p5 hi2 hj1 hj2 hjn (by omega)]
                      let t : Fin n := ⟨k.1 + 1, by omega⟩
                      have ht1 : t + 1 = ⟨0, by omega⟩ := by
                        ext; rw [Fin.val_add, h1_val]; dsimp only [t]
                        have : k.1 + 1 + 1 = n := by omega
                        rw [this, Nat.mod_self]
                      rw [← ht1]
                      refine ⟨⟨t, rfl⟩,
                        fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                        fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                        fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega,
                        fun h => by have := congrArg Fin.val (redEdge_injective hn3 c0 h); dsimp [t] at this; omega⟩
    · -- Reverse inclusion: every non-deleted red edge and every blue edge is `redEdge c' k`!
      rintro (⟨⟨t, rfl⟩, hne0, hnej1, hnei2, hnej2⟩ | rfl | rfl | rfl | rfl)
      · have ht0 : t.1 ≠ 0 := fun h => hne0 (congrArg (redEdge c0) (Fin.ext h))
        have htj1 : t.1 ≠ j₁.1 := fun h => hnej1 (congrArg (redEdge c0) (Fin.ext h))
        have hti2 : t.1 ≠ i₂.1 := fun h => hnei2 (congrArg (redEdge c0) (Fin.ext h))
        have htj2 : t.1 ≠ j₂.1 := fun h => hnej2 (congrArg (redEdge c0) (Fin.ext h))
        have ht_lt := t.isLt
        by_cases hA : t.1 < i₂.1
        · let k : Fin n := ⟨j₂.1 - i₂.1 + (t.1 - 1), by omega⟩
          refine ⟨k, ?_⟩
          unfold redEdge c'; simp only [Equiv.trans_apply]
          have hkv : k.1 = j₂.1 - i₂.1 + (t.1 - 1) := rfl
          have hk1 : (k + 1).1 = j₂.1 - i₂.1 + t.1 := by
            rw [Fin.val_add, hkv, h1_val, Nat.mod_eq_of_lt (by omega)]; omega
          rw [doubleSwitchPerm_p3 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega),
              doubleSwitchPerm_p3 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega)]
          have ha : (⟨1 + (k.1 - (j₂.1 - i₂.1)), by omega⟩ : Fin n) = t := by ext; dsimp only; omega
          have hb : (⟨1 + ((k + 1).1 - (j₂.1 - i₂.1)), by omega⟩ : Fin n) = t + 1 := by
            ext; dsimp only; rw [hk1, Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]; omega
          rw [ha, hb]
        · by_cases hB : t.1 < j₁.1
          · let k : Fin n := ⟨j₂.1 - j₁.1 + (t.1 - (i₂.1 + 1)), by omega⟩
            refine ⟨k, ?_⟩
            unfold redEdge c'; simp only [Equiv.trans_apply]
            have hkv : k.1 = j₂.1 - j₁.1 + (t.1 - (i₂.1 + 1)) := rfl
            have hk1 : (k + 1).1 = j₂.1 - j₁.1 + (t.1 - i₂.1) := by
              rw [Fin.val_add, hkv, h1_val, Nat.mod_eq_of_lt (by omega)]; omega
            rw [doubleSwitchPerm_p2 hi2 hj1 hj2 hjn (by omega) (by omega),
                doubleSwitchPerm_p2 hi2 hj1 hj2 hjn (by omega) (by omega)]
            have ha : (⟨i₂.1 + 1 + (k.1 - (j₂.1 - j₁.1)), by omega⟩ : Fin n) = t := by ext; dsimp only; omega
            have hb : (⟨i₂.1 + 1 + ((k + 1).1 - (j₂.1 - j₁.1)), by omega⟩ : Fin n) = t + 1 := by
              ext; dsimp only; rw [hk1, Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]; omega
            rw [ha, hb]
          · by_cases hC : t.1 < j₂.1
            · let k : Fin n := ⟨t.1 - (j₁.1 + 1), by omega⟩
              refine ⟨k, ?_⟩
              unfold redEdge c'; simp only [Equiv.trans_apply]
              have hkv : k.1 = t.1 - (j₁.1 + 1) := rfl
              have hk1 : (k + 1).1 = t.1 - j₁.1 := by
                rw [Fin.val_add, hkv, h1_val, Nat.mod_eq_of_lt (by omega)]; omega
              rw [doubleSwitchPerm_p1 hi2 hj1 hj2 hjn (by omega),
                  doubleSwitchPerm_p1 hi2 hj1 hj2 hjn (by omega)]
              have ha : (⟨j₁.1 + 1 + k.1, by omega⟩ : Fin n) = t := by ext; dsimp only; omega
              have hb : (⟨j₁.1 + 1 + (k + 1).1, by omega⟩ : Fin n) = t + 1 := by
                ext; dsimp only; rw [hk1, Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]; omega
              rw [ha, hb]
            · let k : Fin n := ⟨t.1 - 1, by omega⟩
              refine ⟨k, ?_⟩
              unfold redEdge c'; simp only [Equiv.trans_apply]
              have hkv : k.1 = t.1 - 1 := rfl
              have hk1 : (k + 1).1 = t.1 := by
                rw [Fin.val_add, hkv, h1_val, Nat.mod_eq_of_lt (by omega)]; omega
              by_cases hlast : t.1 = n - 1
              · rw [doubleSwitchPerm_p4 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega) (by omega),
                    doubleSwitchPerm_p5 hi2 hj1 hj2 hjn (by omega)]
                have ha : (⟨k.1 + 1, by omega⟩ : Fin n) = t := by ext; dsimp only; omega
                have hb : (⟨0, by omega⟩ : Fin n) = t + 1 := by
                  ext; dsimp only; rw [Fin.val_add, hlast, h1_val]
                  have : n - 1 + 1 = n := by omega
                  rw [this, Nat.mod_self]
                rw [ha, hb]
              · rw [doubleSwitchPerm_p4 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega) (by omega),
                    doubleSwitchPerm_p4 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega) (by omega)]
                have ha : (⟨k.1 + 1, by omega⟩ : Fin n) = t := by ext; dsimp only; omega
                have hb : (⟨(k + 1).1 + 1, by omega⟩ : Fin n) = t + 1 := by
                  ext; dsimp only; rw [hk1, Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
                rw [ha, hb]
      · -- `s(c0 0, c0 (j₁ + 1))` at `k = n - 1`
        let k : Fin n := ⟨n - 1, by omega⟩
        refine ⟨k, ?_⟩
        unfold redEdge c'; simp only [Equiv.trans_apply]
        have hkv : k.1 = n - 1 := rfl
        have hk1 : (k + 1).1 = 0 := by
          rw [Fin.val_add, hkv, h1_val]; have : n - 1 + 1 = n := by omega
          rw [this, Nat.mod_self]
        rw [doubleSwitchPerm_p5 hi2 hj1 hj2 hjn (by omega),
            doubleSwitchPerm_p1 hi2 hj1 hj2 hjn (by omega)]
        have ha : (⟨0, by omega⟩ : Fin n) = 0 := rfl
        have hb : (⟨j₁.1 + 1 + (k + 1).1, by omega⟩ : Fin n) = j₁ + 1 := by
          ext; dsimp only; rw [hk1, hj1s_eq]
        rw [ha, hb]
      · -- `s(c0 1, c0 j₁)` at `k = j₂ - i₂ - 1`
        let k : Fin n := ⟨j₂.1 - i₂.1 - 1, by omega⟩
        refine ⟨k, ?_⟩
        unfold redEdge c'; simp only [Equiv.trans_apply]
        have hkv : k.1 = j₂.1 - i₂.1 - 1 := rfl
        have hk1 : (k + 1).1 = j₂.1 - i₂.1 := by
          rw [Fin.val_add, hkv, h1_val, Nat.mod_eq_of_lt (by omega)]; omega
        rw [doubleSwitchPerm_p2 hi2 hj1 hj2 hjn (by omega) (by omega),
            doubleSwitchPerm_p3 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega)]
        have ha : (⟨i₂.1 + 1 + (k.1 - (j₂.1 - j₁.1)), by omega⟩ : Fin n) = j₁ := by ext; dsimp only; omega
        have hb : (⟨1 + ((k + 1).1 - (j₂.1 - i₂.1)), by omega⟩ : Fin n) = 1 := by
          ext; dsimp only; rw [hk1, h1_val]; omega
        rw [ha, hb, Sym2.eq_swap]
      · -- `s(c0 i₂, c0 (j₂ + 1))` at `k = j₂ - 1`
        let k : Fin n := ⟨j₂.1 - 1, by omega⟩
        refine ⟨k, ?_⟩
        unfold redEdge c'; simp only [Equiv.trans_apply]
        have hkv : k.1 = j₂.1 - 1 := rfl
        have hk1 : (k + 1).1 = j₂.1 := by
          rw [Fin.val_add, hkv, h1_val, Nat.mod_eq_of_lt (by omega)]; omega
        rw [doubleSwitchPerm_p3 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega),
            doubleSwitchPerm_p4 hi2 hj1 hj2 hjn (by omega) (by omega) (by omega) (by omega)]
        have ha : (⟨1 + (k.1 - (j₂.1 - i₂.1)), by omega⟩ : Fin n) = i₂ := by ext; dsimp only; omega
        have hb : (⟨(k + 1).1 + 1, by omega⟩ : Fin n) = j₂ + 1 := by
          ext; dsimp only; rw [hk1, hj2s_eq]
        rw [ha, hb]
      · -- `s(c0 (i₂ + 1), c0 j₂)` at `k = j₂ - j₁ - 1`
        let k : Fin n := ⟨j₂.1 - j₁.1 - 1, by omega⟩
        refine ⟨k, ?_⟩
        unfold redEdge c'; simp only [Equiv.trans_apply]
        have hkv : k.1 = j₂.1 - j₁.1 - 1 := rfl
        have hk1 : (k + 1).1 = j₂.1 - j₁.1 := by
          rw [Fin.val_add, hkv, h1_val, Nat.mod_eq_of_lt (by omega)]; omega
        rw [doubleSwitchPerm_p1 hi2 hj1 hj2 hjn (by omega),
            doubleSwitchPerm_p2 hi2 hj1 hj2 hjn (by omega) (by omega)]
        have ha : (⟨j₁.1 + 1 + k.1, by omega⟩ : Fin n) = j₂ := by ext; dsimp only; omega
        have hb : (⟨i₂.1 + 1 + ((k + 1).1 - (j₂.1 - j₁.1)), by omega⟩ : Fin n) = i₂ + 1 := by
          ext; dsimp only; rw [hk1, hi2s_eq]; dsimp only; omega
        rw [ha, hb, Sym2.eq_swap]
  have hHam : IsHamiltonCycleEdges G (multiSwitch c {r₁, r₂}) := by
    rw [← hcyc_eq]
    refine isHamiltonCycleEdges_of_cycleOrder G hn3 c' fun k => ?_
    have hk_mem : redEdge c' k ∈ multiSwitch c {r₁, r₂} := hcyc_eq ▸ mem_image_of_mem _ (mem_univ k)
    rcases mem_union.mp hk_mem with hred | hblue
    · rcases mem_image.mp (mem_sdiff.mp hred).1 with ⟨t, _, ht⟩
      rw [← ht]; exact hR t
    · rcases mem_biUnion.mp hblue with ⟨r, hrQ, hre⟩
      simp only [mem_insert, mem_singleton] at hrQ
      rcases hrQ with rfl | rfl <;>
        · simp only [AltRect.blueEdges, mem_insert, mem_singleton] at hre
          rcases hre with h1 | h2
          · rw [h1]; exact r.hblue1
          · rw [h2]; exact r.hblue2
  have hne : multiSwitch c {r₁, r₂} ≠ cycleEdges c := by
    intro hEq
    have hb1 : r₁.blue1 ∈ multiSwitch c {r₁, r₂} :=
      mem_union_right _ (mem_biUnion.mpr ⟨r₁, by simp, by simp [AltRect.blueEdges]⟩)
    rw [hEq] at hb1
    exact r₁.hblue1_not_R hb1
  have hpres : cycleEdges c \ (r₁.redEdges ∪ r₂.redEdges) ⊆ multiSwitch c {r₁, r₂} := by
    unfold multiSwitch
    have hbi : ({r₁, r₂} : Finset (AltRect G c)).biUnion AltRect.redEdges =
        r₁.redEdges ∪ r₂.redEdges := by ext x; simp
    rw [hbi]
    exact subset_union_left
  exact ⟨hHam, hne, hpres⟩

/-- Unconditional double-switch theorem: ANY two vertex-disjoint interlacing rectangles `r₁, r₂`
(regardless of whether either is twisted or separating) yield a second Hamilton cycle preserving
all edges outside `r₁.redEdges ∪ r₂.redEdges`. -/
theorem double_switch_interlacing_second_hamilton (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (c : Fin n ≃ V) (hR : ∀ i : Fin n, redEdge c i ∈ G.edgeSet)
    (r₁ r₂ : AltRect G c) (hvd : VertexDisjoint r₁ r₂)
    (hint : Interlaces r₁.i r₁.j r₂.i r₂.j) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ cycleEdges c ∧
      (cycleEdges c \ (r₁.redEdges ∪ r₂.redEdges) ⊆ H) := by
  cases hk₁ : r₁.kind
  · obtain ⟨hHam, hne, hpres⟩ := single_switch_ne_and_preserves G c hR r₁ hk₁
    exact ⟨switchRect c r₁, hHam, hne,
      (sdiff_subset_sdiff Subset.rfl subset_union_left).trans hpres⟩
  · cases hk₂ : r₂.kind
    · obtain ⟨hHam, hne, hpres⟩ := single_switch_ne_and_preserves G c hR r₂ hk₂
      exact ⟨switchRect c r₂, hHam, hne,
        (sdiff_subset_sdiff Subset.rfl subset_union_right).trans hpres⟩
    · obtain ⟨hHam, hne, hpres⟩ :=
        double_switch_interlacing_hamilton G c hR r₁ r₂ hvd hint hk₁ hk₂
      exact ⟨multiSwitch c {r₁, r₂}, hHam, hne, hpres⟩

/-- A cyclic arc `[start, start + len)` of red-edge positions on `Fin n`. -/
structure CycInterval (n : ℕ) [NeZero n] where
  start : Fin n
  len : ℕ
  hlen : len ≤ n

/-- Membership of a red-edge index `k : Fin n` in a cyclic interval `I`. -/
def CycInterval.Mem {n : ℕ} [NeZero n] (I : CycInterval n) (k : Fin n) : Prop :=
  (k - I.start).val < I.len

/-- **Same-Pair Order-Correlation Theorem**:
Suppose two vertex-disjoint reference rectangles `r₁, r₂ : RefRect G c ε` lie between the same two
disjoint cyclic intervals `I_a, I_b` with the same reference sign `σ = r₁.sigma = r₂.sigma`.
Write `ord_a : Bool` for whether `r₁.i` precedes `r₂.i` in `I_a`'s reference direction (so in `c`'s
cyclic order along `I_a`, `(r₁.i - I_a.start).val < (r₂.i - I_a.start).val ↔ (ord_a == ε a)`), and
similarly `ord_b : Bool` on `I_b`.
If the reference order correlation equals `-σ` (i.e., `(ord_a == ord_b) = !σ`), then there exists
a second Hamilton cycle `H ≠ cycleEdges c` preserving all edges outside `r₁.redEdges ∪ r₂.redEdges`. -/
theorem same_pair_order_correlation_second_hamilton (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (c : Fin n ≃ V) (hR : ∀ i : Fin n, redEdge c i ∈ G.edgeSet)
    {ι : Type*} (ε : ι → Bool) (r₁ r₂ : RefRect G c ε)
    (ha : r₁.a = r₂.a) (hb : r₁.b = r₂.b)
    (hvd : VertexDisjoint r₁.toAltRect r₂.toAltRect)
    (I_a I_b : CycInterval n)
    (hdisj_ab : ∀ k : Fin n, ¬ (I_a.Mem k ∧ I_b.Mem k))
    (hI_a_block : ∀ x y : Fin n, I_a.Mem x → I_b.Mem y → (y - I_a.start).val ≥ I_a.len)
    (hr1i : I_a.Mem r₁.i) (hr2i : I_a.Mem r₂.i) (hr1j : I_b.Mem r₁.j) (hr2j : I_b.Mem r₂.j)
    (hblock_b : ∀ x y : Fin n, I_b.Mem x → I_b.Mem y →
      ((x - I_a.start).val < (y - I_a.start).val ↔ (x - I_b.start).val < (y - I_b.start).val))
    (ord_a ord_b : Bool)
    (hord_a : decide ((r₁.i - I_a.start).val < (r₂.i - I_a.start).val) = (ord_a == ε r₁.a))
    (hord_b : decide ((r₁.j - I_b.start).val < (r₂.j - I_b.start).val) = (ord_b == ε r₁.b))
    (hcorr : (ord_a == ord_b) = !r₁.sigma) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ cycleEdges c ∧
      (cycleEdges c \ (r₁.toAltRect.redEdges ∪ r₂.toAltRect.redEdges) ⊆ H) := by
  by_cases htw : (ε r₁.a == ε r₁.b) = r₁.sigma
  · have hk1 : r₁.toAltRect.kind = .twisted := r₁.toAltRect_kind_eq_twisted_iff.mpr htw
    obtain ⟨hHam, hne, hpres⟩ := single_switch_ne_and_preserves G c hR r₁.toAltRect hk1
    exact ⟨switchRect c r₁.toAltRect, hHam, hne,
      (sdiff_subset_sdiff Subset.rfl subset_union_left).trans hpres⟩
  · -- When `ε a · ε b = -σ`, actual order along `c` agrees (`(r₁.i < r₂.i) ↔ (r₁.j < r₂.j)`),
    -- so `r₁` and `r₂` interlace!
    have hsame_ord : decide ((r₁.i - I_a.start).val < (r₂.i - I_a.start).val) =
        decide ((r₁.j - I_b.start).val < (r₂.j - I_b.start).val) := by
      rw [hord_a, hord_b]
      cases h1 : ε r₁.a <;> cases h2 : ε r₁.b <;> cases h3 : ord_a <;> cases h4 : ord_b <;>
        cases h5 : r₁.sigma <;> simp_all
    have hne_i : r₁.i ≠ r₂.i := fun h =>
      Finset.disjoint_left.mp hvd
        (show r₁.i ∈ ({r₁.toAltRect.i, r₁.toAltRect.i + 1, r₁.toAltRect.j, r₁.toAltRect.j + 1} : Finset (Fin n)) by
          simp [RefRect.toAltRect])
        (show r₁.i ∈ ({r₂.toAltRect.i, r₂.toAltRect.i + 1, r₂.toAltRect.j, r₂.toAltRect.j + 1} : Finset (Fin n)) by
          simp [RefRect.toAltRect, h])
    have hne_j : r₁.j ≠ r₂.j := fun h =>
      Finset.disjoint_left.mp hvd
        (show r₁.j ∈ ({r₁.toAltRect.i, r₁.toAltRect.i + 1, r₁.toAltRect.j, r₁.toAltRect.j + 1} : Finset (Fin n)) by
          simp [RefRect.toAltRect])
        (show r₁.j ∈ ({r₂.toAltRect.i, r₂.toAltRect.i + 1, r₂.toAltRect.j, r₂.toAltRect.j + 1} : Finset (Fin n)) by
          simp [RefRect.toAltRect, h])
    have hne_ij : r₁.i ≠ r₂.j := fun h => hdisj_ab r₁.i ⟨hr1i, h ▸ hr2j⟩
    have hne_ji : r₁.j ≠ r₂.i := fun h => hdisj_ab r₂.i ⟨hr2i, h ▸ hr1j⟩
    -- Compare positions shifted by `I_a.start`: `r₁.i, r₂.i < I_a.len ≤ r₁.j, r₂.j < n`.
    have hi1_lt : (r₁.i - I_a.start).val < I_a.len := hr1i
    have hi2_lt : (r₂.i - I_a.start).val < I_a.len := hr2i
    have hj1_ge : I_a.len ≤ (r₁.j - I_a.start).val := hI_a_block r₁.i r₁.j hr1i hr1j
    have hj2_ge : I_a.len ≤ (r₂.j - I_a.start).val := hI_a_block r₁.i r₂.j hr1i hr2j
    have hint : Interlaces r₁.i r₁.j r₂.i r₂.j := by
      rw [← interlaces_shift I_a.start]
      set x₁ := r₁.i - I_a.start; set y₁ := r₁.j - I_a.start
      set x₂ := r₂.i - I_a.start; set y₂ := r₂.j - I_a.start
      have hx12 : x₁ ≠ x₂ := fun h => hne_i (sub_left_inj.mp h)
      have hy12 : y₁ ≠ y₂ := fun h => hne_j (sub_left_inj.mp h)
      have hxy1 : x₁ ≠ y₁ := fun h => by have := congrArg Fin.val h; omega
      have hxy2 : x₂ ≠ y₂ := fun h => by have := congrArg Fin.val h; omega
      have hx1y2 : x₁ ≠ y₂ := fun h => by have := congrArg Fin.val h; omega
      have hy1x2 : y₁ ≠ x₂ := fun h => by have := congrArg Fin.val h; omega
      refine ⟨hxy1, hxy2, hx12, hx1y2, hy1x2, hy12, ?_⟩
      -- Compute `(a - x₁).val` from `x₁ < y₁` and `x₂ < I_a.len ≤ y₂`!
      have hsub_lt : ∀ a b : Fin n, a.1 < b.1 → (b - a).1 = b.1 - a.1 := fun a b h =>
        fin_val_sub_of_le (le_of_lt h)
      have hsub_gt : ∀ a b : Fin n, b.1 < a.1 → (b - a).1 = n + b.1 - a.1 := fun a b h => by
        have hlt : ¬ a ≤ b := not_le.mpr h
        rw [Fin.sub_def]
        have : n - a.1 + b.1 < n := by omega
        simp only [Nat.mod_eq_of_lt this]; omega
      have hdy1 : (y₁ - x₁).1 = y₁.1 - x₁.1 := hsub_lt x₁ y₁ (by omega)
      have hsame_ab : (x₁.1 < x₂.1) ↔ (y₁.1 < y₂.1) := by
        rw [hblock_b r₁.j r₂.j hr1j hr2j]
        exact ⟨fun h => of_decide_eq_true (hsame_ord.symm.trans (decide_eq_true h)),
               fun h => of_decide_eq_true (hsame_ord.trans (decide_eq_true h))⟩
      by_cases hx : x₁.1 < x₂.1
      · have hy : y₁.1 < y₂.1 := hsame_ab.mp hx
        have hdx2 : (x₂ - x₁).1 = x₂.1 - x₁.1 := hsub_lt x₁ x₂ hx
        have hdy2 : (y₂ - x₁).1 = y₂.1 - x₁.1 := hsub_lt x₁ y₂ (by omega)
        intro hiff
        have h1 : (x₂ - x₁).1 < (y₁ - x₁).1 := by omega
        have h2 : (y₂ - x₁).1 < (y₁ - x₁).1 := hiff.mp h1
        omega
      · have hx' : x₂.1 < x₁.1 := by
          have : x₁.1 ≠ x₂.1 := fun h => hx12 (Fin.ext h)
          omega
        have hy' : y₂.1 < y₁.1 := by
          have hny : ¬ y₁.1 < y₂.1 := fun h => hx (hsame_ab.mpr h)
          have : y₁.1 ≠ y₂.1 := fun h => hy12 (Fin.ext h)
          omega
        have hdx2 : (x₂ - x₁).1 = n + x₂.1 - x₁.1 := hsub_gt x₁ x₂ hx'
        have hdy2 : (y₂ - x₁).1 = y₂.1 - x₁.1 := hsub_lt x₁ y₂ (by omega)
        have hy1_lt := y₁.isLt; have hx2_lt := x₂.isLt
        intro hiff
        have h1 : (y₂ - x₁).1 < (y₁ - x₁).1 := by omega
        have h2 : (x₂ - x₁).1 < (y₁ - x₁).1 := hiff.mpr h1
        omega
    exact double_switch_interlacing_second_hamilton G c hR r₁.toAltRect r₂.toAltRect hvd hint

/-- **Complete-6-Pair Structural Subclass Theorem**:
Let `B₀, B₁, B₂, B₃` be 4 pairwise vertex-disjoint cyclic blocks on `(G, c)` listed in their
cyclic order along `c` (so `a₀ < a₁ < a₂ < a₃ < n` for all `a_t ∈ B_t` after shifting by some
basepoint `s : Fin n`).
If there is at least one alternating rectangle between `B₀` and `B₂` and at least one alternating
rectangle between `B₁` and `B₃` (in particular, if ALL 6 unordered pairs among 4 disjoint intervals
have at least one rectangle), then there exists a second Hamilton cycle `H ≠ cycleEdges c`
preserving every edge of `R` outside those two rectangles (hence preserving all 8 cut edges)! -/
theorem complete_six_pairs_second_hamilton (G : SimpleGraph V) {n : ℕ} [NeZero n] (c : Fin n ≃ V)
    (hR : ∀ i : Fin n, redEdge c i ∈ G.edgeSet)
    (B : Fin 4 → Finset (Fin n))
    (hB_vdisj : ∀ p q : Fin 4, p ≠ q →
      Disjoint ((B p).biUnion fun k => ({k, k + 1} : Finset (Fin n)))
        ((B q).biUnion fun k => ({k, k + 1} : Finset (Fin n))))
    (s : Fin n)
    (hB_order : ∀ p q : Fin 4, p < q → ∀ x ∈ B p, ∀ y ∈ B q, (x - s).val < (y - s).val)
    (hpair : ∀ p q : Fin 4, p ≠ q → ∃ r : AltRect G c, r.i ∈ B p ∧ r.j ∈ B q) :
    ∃ (r₁ r₂ : AltRect G c) (H : Finset (Sym2 V)),
      IsHamiltonCycleEdges G H ∧ H ≠ cycleEdges c ∧
      (cycleEdges c \ (r₁.redEdges ∪ r₂.redEdges) ⊆ H) := by
  obtain ⟨r₁, hr1i, hr1j⟩ := hpair 0 2 (by decide)
  obtain ⟨r₂, hr2i, hr2j⟩ := hpair 1 3 (by decide)
  have hvd : VertexDisjoint r₁ r₂ := by
    unfold VertexDisjoint
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hsub1 : ({r₁.i, r₁.i + 1, r₁.j, r₁.j + 1} : Finset (Fin n)) ⊆
        ((B 0).biUnion fun k => {k, k + 1}) ∪ ((B 2).biUnion fun k => {k, k + 1}) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_union_left _ (mem_biUnion.mpr ⟨r₁.i, hr1i, by simp⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨r₁.i, hr1i, by simp⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨r₁.j, hr1j, by simp⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨r₁.j, hr1j, by simp⟩)
    have hsub2 : ({r₂.i, r₂.i + 1, r₂.j, r₂.j + 1} : Finset (Fin n)) ⊆
        ((B 1).biUnion fun k => {k, k + 1}) ∪ ((B 3).biUnion fun k => {k, k + 1}) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_union_left _ (mem_biUnion.mpr ⟨r₂.i, hr2i, by simp⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨r₂.i, hr2i, by simp⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨r₂.j, hr2j, by simp⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨r₂.j, hr2j, by simp⟩)
    rcases mem_union.mp (hsub1 hx1) with h0 | h2 <;> rcases mem_union.mp (hsub2 hx2) with h1 | h3
    · exact Finset.disjoint_left.mp (hB_vdisj 0 1 (by decide)) h0 h1
    · exact Finset.disjoint_left.mp (hB_vdisj 0 3 (by decide)) h0 h3
    · exact Finset.disjoint_left.mp (hB_vdisj 2 1 (by decide)) h2 h1
    · exact Finset.disjoint_left.mp (hB_vdisj 2 3 (by decide)) h2 h3
  have hint : Interlaces r₁.i r₁.j r₂.i r₂.j := by
    rw [← interlaces_shift s]
    set x₀ := r₁.i - s; set x₁ := r₂.i - s; set x₂ := r₁.j - s; set x₃ := r₂.j - s
    have h01 : x₀.1 < x₁.1 := hB_order 0 1 (by decide) _ hr1i _ hr2i
    have h12 : x₁.1 < x₂.1 := hB_order 1 2 (by decide) _ hr2i _ hr1j
    have h23 : x₂.1 < x₃.1 := hB_order 2 3 (by decide) _ hr1j _ hr2j
    refine ⟨fun h => by rw [h] at h01; omega, fun h => by rw [h] at h12; omega,
      fun h => by rw [h] at h01; omega, fun h => by rw [h] at h01; omega,
      fun h => by rw [h] at h12; omega, fun h => by rw [h] at h23; omega, ?_⟩
    have hsub_lt : ∀ a b : Fin n, a.1 < b.1 → (b - a).1 = b.1 - a.1 := fun a b h =>
      fin_val_sub_of_le (le_of_lt h)
    have h1 : (x₁ - x₀).1 = x₁.1 - x₀.1 := hsub_lt x₀ x₁ h01
    have h2 : (x₂ - x₀).1 = x₂.1 - x₀.1 := hsub_lt x₀ x₂ (by omega)
    have h3 : (x₃ - x₀).1 = x₃.1 - x₀.1 := hsub_lt x₀ x₃ (by omega)
    intro hiff
    have ha : (x₁ - x₀).1 < (x₂ - x₀).1 := by omega
    have hb : (x₃ - x₀).1 < (x₂ - x₀).1 := hiff.mp ha
    omega
  obtain ⟨H, hHam, hne, hpres⟩ := double_switch_interlacing_second_hamilton G c hR r₁ r₂ hvd hint
  exact ⟨r₁, r₂, H, hHam, hne, hpres⟩

end DoubleSwitch

/-! ### Section 5: Exact Ear-Lemma Characterization for Pairwise Vertex-Disjoint Pools -/

section DisjointPoolEarLemma

variable {V : Type*} [DecidableEq V]

/-- **Exact Ear-Lemma Characterization for Pairwise Vertex-Disjoint Rectangle Pools**:
Let `P` be a finite pool of pairwise vertex-disjoint alternating rectangles on a Hamilton cycle
`cycleEdges c` of `G`. Then there exists a nonempty subset `Q ⊆ P` whose simultaneous switch
`multiSwitch c Q` is a Hamilton cycle of `G` if and only if `P` contains either:
1. an individually Hamiltonian (`twisted`) rectangle, or
2. two distinct rectangles that interlace around `c`. -/
theorem disjoint_pool_switch_iff (G : SimpleGraph V) {n : ℕ} [NeZero n] (c : Fin n ≃ V)
    (hR : ∀ i : Fin n, redEdge c i ∈ G.edgeSet)
    (P : Finset (AltRect G c))
    (hdisj : ∀ r₁ ∈ P, ∀ r₂ ∈ P, r₁ ≠ r₂ → VertexDisjoint r₁ r₂) :
    (∃ Q : Finset (AltRect G c), Q ⊆ P ∧ Q.Nonempty ∧ IsHamiltonCycleEdges G (multiSwitch c Q)) ↔
      (∃ r ∈ P, r.kind = .twisted) ∨
      (∃ r₁ ∈ P, ∃ r₂ ∈ P, r₁ ≠ r₂ ∧ Interlaces r₁.i r₁.j r₂.i r₂.j) := by
  constructor
  · -- Necessity (Ear Lemma!): assume all `r ∈ P` are separating and no pair interlaces.
    rintro ⟨Q, hQP, hQne, hHam⟩
    by_contra hnone
    push Not at hnone
    obtain ⟨hall_sep, hno_int⟩ := hnone
    have hsep : ∀ r ∈ Q, r.kind = .separating := fun r hr => by
      cases hk : r.kind
      · exact absurd hk (hall_sep r (hQP hr))
      · rfl
    -- Consider all oriented chords `(r, b) ∈ Q × Bool`: `b = false` means arc `(r.i, r.j)`,
    -- `b = true` means arc `(r.j, r.i)`. Pick one minimizing arc width `(stop - start).val`!
    let startOf : AltRect G c × Bool → Fin n := fun p => if p.2 then p.1.j else p.1.i
    let stopOf : AltRect G c × Bool → Fin n := fun p => if p.2 then p.1.i else p.1.j
    let width : AltRect G c × Bool → ℕ := fun p => (stopOf p - startOf p).val
    let chords : Finset (AltRect G c × Bool) := Q.product ({false, true} : Finset Bool)
    have hchords_ne : chords.Nonempty := by
      obtain ⟨r0, hr0⟩ := hQne
      exact ⟨(r0, false), mem_product.mpr ⟨hr0, by simp⟩⟩
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image chords width hchords_ne
    have hr₀_Q : p₀.1 ∈ Q := (mem_product.mp hp₀_mem).1
    have hn4 : 4 ≤ n := four_le_of_disj_edges p₀.1.hij_disj
    let a₀ : Fin n := startOf p₀
    let b₀ : Fin n := stopOf p₀
    have ha₀b₀_disj : a₀ ≠ b₀ ∧ a₀ + 1 ≠ b₀ ∧ b₀ + 1 ≠ a₀ := by
      dsimp [a₀, b₀, startOf, stopOf]
      cases p₀.2
      · exact p₀.1.hij_disj
      · exact ⟨p₀.1.hij_disj.1.symm, p₀.1.hij_disj.2.2, p₀.1.hij_disj.2.1⟩
    have hw_bounds : 2 ≤ (b₀ - a₀).val ∧ (b₀ - a₀).val + 2 ≤ n := by
      have hlt := (b₀ - a₀).isLt
      have hne0 : (b₀ - a₀).val ≠ 0 := fun h => ha₀b₀_disj.1 (sub_eq_zero.mp (Fin.ext h)).symm
      have hne1 : (b₀ - a₀).val ≠ 1 := fun h => ha₀b₀_disj.2.1 (by
        have hfin : b₀ - a₀ = 1 := Fin.ext (h.trans (fin_val_one (by omega)).symm)
        have := congrArg (a₀ + ·) hfin; simpa using this.symm)
      have hne_last : (b₀ - a₀).val ≠ n - 1 := fun h => ha₀b₀_disj.2.2 (by
        have hfin : b₀ - a₀ + 1 = 0 := Fin.ext (by
          rw [Fin.val_add, h, fin_val_one (by omega), Fin.val_zero]
          have : n - 1 + 1 = n := by omega
          rw [this, Nat.mod_self])
        have := congrArg (a₀ + ·) hfin
        have hL : a₀ + (b₀ - a₀ + 1) = b₀ + 1 := by abel
        rw [hL, add_zero] at this; exact this)
      omega
    -- Define the ear vertex set `U = {c k | 1 ≤ (k - a₀).val ≤ (b₀ - a₀).val}`!
    let U : Finset V :=
      (univ.filter fun k : Fin n => 1 ≤ (k - a₀).val ∧ (k - a₀).val ≤ (b₀ - a₀).val).image c
    have h_a1_in : c (a₀ + 1) ∈ U := by
      refine mem_image.mpr ⟨a₀ + 1, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      have h1 : (a₀ + 1 - a₀).val = 1 := by
        have : a₀ + 1 - a₀ = 1 := by abel
        rw [this, fin_val_one (by omega)]
      omega
    have h_a0_not : c a₀ ∉ U := by
      intro hmem
      rcases mem_image.mp hmem with ⟨k, hkU, hkEq⟩
      have hk : k = a₀ := c.injective hkEq
      have := (mem_filter.mp hkU).2
      rw [hk, sub_self, Fin.val_zero] at this; omega
    -- Ear property: for EVERY `r ∈ Q` with `r ≠ p₀.1`, NEITHER `r.i` NOR `r.j` lies in `(a₀, b₀]`!
    have hear : ∀ r ∈ Q, r ≠ p₀.1 →
        (b₀ - a₀).val < (r.i - a₀).val ∧ (b₀ - a₀).val < (r.j - a₀).val := by
      intro r hrQ hne
      have hvd : VertexDisjoint p₀.1 r := hdisj p₀.1 (hQP hr₀_Q) r (hQP hrQ) hne.symm
      have hdisj_idx : ∀ x ∈ ({a₀, a₀ + 1, b₀, b₀ + 1} : Finset (Fin n)),
          ∀ y ∈ ({r.i, r.i + 1, r.j, r.j + 1} : Finset (Fin n)), x ≠ y := by
        intro x hx y hy hEq
        have hx' : x ∈ ({p₀.1.i, p₀.1.i + 1, p₀.1.j, p₀.1.j + 1} : Finset (Fin n)) := by
          dsimp [a₀, b₀, startOf, stopOf] at hx
          cases hp2 : p₀.2 <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte,
            mem_insert, mem_singleton] at hx ⊢ <;> tauto
        exact Finset.disjoint_left.mp hvd hx' (hEq ▸ hy)
      have hne_i0 : r.i ≠ a₀ := (hdisj_idx a₀ (by simp) r.i (by simp)).symm
      have hne_j0 : r.j ≠ a₀ := (hdisj_idx a₀ (by simp) r.j (by simp)).symm
      have hne_ib : r.i ≠ b₀ := (hdisj_idx b₀ (by simp) r.i (by simp)).symm
      have hne_jb : r.j ≠ b₀ := (hdisj_idx b₀ (by simp) r.j (by simp)).symm
      have hri_pos : 0 < (r.i - a₀).val := Nat.pos_of_ne_zero fun h => hne_i0 (sub_eq_zero.mp (Fin.ext h))
      have hrj_pos : 0 < (r.j - a₀).val := Nat.pos_of_ne_zero fun h => hne_j0 (sub_eq_zero.mp (Fin.ext h))
      have hri_neb : (r.i - a₀).val ≠ (b₀ - a₀).val := fun h => hne_ib (sub_left_inj.mp (Fin.ext h))
      have hrj_neb : (r.j - a₀).val ≠ (b₀ - a₀).val := fun h => hne_jb (sub_left_inj.mp (Fin.ext h))
      -- Non-interlacing forces `((r.i - a₀).val < (b₀ - a₀).val) ↔ ((r.j - a₀).val < (b₀ - a₀).val)`!
      have hnot_int : ¬ Interlaces a₀ b₀ r.i r.j := by
        intro hi
        have hi' : Interlaces p₀.1.i p₀.1.j r.i r.j := by
          dsimp [a₀, b₀, startOf, stopOf] at hi
          cases hp2 : p₀.2
          · simpa [hp2] using hi
          · simp only [hp2, ↓reduceIte] at hi
            -- Swapping `(i₁, j₁)` preserves `Interlaces`!
            rcases hi with ⟨h1, h2, h3, h4, h5, h6, h7⟩
            refine ⟨h1.symm, h2, h5, h6, h3, h4, ?_⟩
            -- Rotate by `p₀.1.j`: in `Fin n`, `x ∈ (j, i) ↔ x ∉ (i, j)` for `x ∉ {i, j}`!
            have hflip : ∀ x : Fin n, x ≠ p₀.1.i → x ≠ p₀.1.j →
                ((x - p₀.1.i).val < (p₀.1.j - p₀.1.i).val ↔ ¬ (x - p₀.1.j).val < (p₀.1.i - p₀.1.j).val) := by
              intro x hxi hxj
              have hij_ne : (p₀.1.i - p₀.1.j).val ≠ 0 := fun h => h1 (sub_eq_zero.mp (Fin.ext h)).symm
              have hxj_ne : (x - p₀.1.j).val ≠ 0 := fun h => hxj (sub_eq_zero.mp (Fin.ext h))
              have hxi_ne : (x - p₀.1.j).val ≠ (p₀.1.i - p₀.1.j).val := fun h => hxi (sub_left_inj.mp (Fin.ext h))
              have hsum1 : (p₀.1.j - p₀.1.i).val = n - (p₀.1.i - p₀.1.j).val := by
                have hneg : p₀.1.j - p₀.1.i = -(p₀.1.i - p₀.1.j) := by abel
                have hne0 : p₀.1.i - p₀.1.j ≠ 0 := fun h => hij_ne (congrArg Fin.val h)
                rw [hneg, Fin.val_neg]; simp [hne0]
              have hsub_eq : x - p₀.1.i = (x - p₀.1.j) - (p₀.1.i - p₀.1.j) := by abel
              rw [hsub_eq, hsum1]
              by_cases hlt : (x - p₀.1.j).val < (p₀.1.i - p₀.1.j).val
              · have hv : ((x - p₀.1.j) - (p₀.1.i - p₀.1.j)).val =
                    n - (p₀.1.i - p₀.1.j).val + (x - p₀.1.j).val := by
                  rw [Fin.sub_def]
                  have : n - (p₀.1.i - p₀.1.j).val + (x - p₀.1.j).val < n := by omega
                  exact Nat.mod_eq_of_lt this
                rw [hv]; exact iff_of_false (by omega) (not_not.mpr hlt)
              · have hv : ((x - p₀.1.j) - (p₀.1.i - p₀.1.j)).val =
                    (x - p₀.1.j).val - (p₀.1.i - p₀.1.j).val :=
                  fin_val_sub_of_le (not_lt.mp hlt)
                have hx_lt := (x - p₀.1.j).isLt
                rw [hv]; exact iff_of_true (by omega) hlt
            rw [hflip r.i h5.symm h3.symm, hflip r.j h6.symm h4.symm]
            intro hiff; exact h7 (not_iff_not.mp hiff)
        exact hno_int p₀.1 (hQP hr₀_Q) r (hQP hrQ) hne.symm hi'
      have hsame_side : ((r.i - a₀).val < (b₀ - a₀).val) ↔ ((r.j - a₀).val < (b₀ - a₀).val) := by
        by_contra hne_iff
        exact hnot_int ⟨ha₀b₀_disj.1, r.hij_disj.1, hne_i0.symm, hne_j0.symm, hne_ib.symm,
          hne_jb.symm, hne_iff⟩
      by_cases hi_in : (r.i - a₀).val < (b₀ - a₀).val
      · -- Both `r.i` and `r.j` lie strictly inside `(a₀, b₀)` → strictly smaller chord!
        exfalso
        have hj_in : (r.j - a₀).val < (b₀ - a₀).val := hsame_side.mp hi_in
        have hrij_ne : (r.i - a₀).val ≠ (r.j - a₀).val := fun h => r.hij_disj.1 (sub_left_inj.mp (Fin.ext h))
        by_cases hlt : (r.i - a₀).val < (r.j - a₀).val
        · have hmin := hp₀_min (r, false) (mem_product.mpr ⟨hrQ, by simp⟩)
          have hw : width (r, false) = (r.j - a₀).val - (r.i - a₀).val := by
            dsimp [width, startOf, stopOf]
            have h1 : r.j - r.i = (r.j - a₀) - (r.i - a₀) := by abel
            rw [h1, fin_val_sub_of_le (le_of_lt hlt)]
          dsimp [width] at hmin
          change (b₀ - a₀).val ≤ width (r, false) at hmin
          rw [hw] at hmin; omega
        · have hgt : (r.j - a₀).val < (r.i - a₀).val := by omega
          have hmin := hp₀_min (r, true) (mem_product.mpr ⟨hrQ, by simp⟩)
          have hw : width (r, true) = (r.i - a₀).val - (r.j - a₀).val := by
            dsimp [width, startOf, stopOf]
            have h1 : r.i - r.j = (r.i - a₀) - (r.j - a₀) := by abel
            rw [h1, fin_val_sub_of_le (le_of_lt hgt)]
          change (b₀ - a₀).val ≤ width (r, true) at hmin
          rw [hw] at hmin; omega
      · have hj_out : ¬ (r.j - a₀).val < (b₀ - a₀).val := fun h => hi_in (hsame_side.mpr h)
        omega
    -- Now prove ZERO edges of `multiSwitch c Q` cross between `U` and `Uᶜ`!
    have hno_cross : ∀ u v : V, u ∈ U → s(u, v) ∈ multiSwitch c Q → v ∈ U := by
      intro u v hu huv
      rcases mem_image.mp hu with ⟨ku, hku, rfl⟩
      rcases (mem_filter.mp hku).2 with ⟨hku1, hku2⟩
      rcases mem_union.mp huv with hred | hblue
      · rcases mem_sdiff.mp hred with ⟨hRmem, hnotDel⟩
        rcases mem_image.mp hRmem with ⟨a, _, haEq⟩
        have ha_ne_a0 : a ≠ a₀ := fun h => hnotDel (mem_biUnion.mpr ⟨p₀.1, hr₀_Q, by
          dsimp [a₀, startOf] at h
          rw [← haEq, h]
          cases hp2 : p₀.2 <;> simp [AltRect.redEdges]⟩)
        have ha_ne_b0 : a ≠ b₀ := fun h => hnotDel (mem_biUnion.mpr ⟨p₀.1, hr₀_Q, by
          dsimp [b₀, stopOf] at h
          rw [← haEq, h]
          cases hp2 : p₀.2 <;> simp [AltRect.redEdges]⟩)
        have ha0_ne : (a - a₀).val ≠ 0 := fun h => ha_ne_a0 (sub_eq_zero.mp (Fin.ext h))
        have hab_ne : (a - a₀).val ≠ (b₀ - a₀).val := fun h => ha_ne_b0 (sub_left_inj.mp (Fin.ext h))
        unfold redEdge at haEq
        rcases Sym2.eq_iff.mp haEq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have haku : a = ku := c.injective h1.symm
          subst haku
          have hv : v = c (a + 1) := h2
          have hsucc : (a + 1 - a₀).val = (a - a₀).val + 1 := by
            have : a + 1 - a₀ = (a - a₀) + 1 := by abel
            rw [this, Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hv]
          exact mem_image.mpr ⟨a + 1, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
        · have haku : a + 1 = ku := c.injective h1.symm
          have hv : v = c a := h2
          have hstep : (ku - a₀).val = (a - a₀).val + 1 := by
            by_cases hlast : (a - a₀).val = n - 1
            · exfalso
              have h0 : (a + 1 - a₀).val = 0 := by
                have : a + 1 - a₀ = (a - a₀) + 1 := by abel
                rw [this, Fin.val_add, hlast, fin_val_one (by omega)]
                have : n - 1 + 1 = n := by omega
                rw [this, Nat.mod_self]
              rw [haku] at h0; omega
            · have : a + 1 - a₀ = (a - a₀) + 1 := by abel
              rw [← haku, this, Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hv]
          exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
      · rcases mem_biUnion.mp hblue with ⟨r, hrQ, hre⟩
        have hsep_r : r.kind = .separating := hsep r hrQ
        by_cases heq : r = p₀.1
        · subst heq
          -- `p₀.1`'s blue edges are `{s(c a₀, c (b₀ + 1)), s(c (a₀ + 1), c b₀)}`!
          have hblue_p0 : p₀.1.blueEdges = {s(c a₀, c (b₀ + 1)), s(c (a₀ + 1), c b₀)} := by
            dsimp [a₀, b₀, startOf, stopOf, AltRect.blueEdges, AltRect.blue1, AltRect.blue2]
            rw [hsep_r]
            cases hp2 : p₀.2
            · simp only [Bool.false_eq_true, ↓reduceIte, RectType.blueEdge1, RectType.blueEdge2]
            · ext x
              simp only [↓reduceIte, RectType.blueEdge1, RectType.blueEdge2, mem_insert,
                mem_singleton]
              rw [Sym2.eq_swap (a := c p₀.1.j), Sym2.eq_swap (a := c (p₀.1.j + 1))]
              tauto
          rw [hblue_p0, mem_insert, mem_singleton] at hre
          have hb1_val : (b₀ + 1 - a₀).val = (b₀ - a₀).val + 1 := by
            have : b₀ + 1 - a₀ = (b₀ - a₀) + 1 := by abel
            rw [this, Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by omega)]
          rcases hre with hAD | hBC
          · rcases Sym2.eq_iff.mp hAD with ⟨h1, _⟩ | ⟨h1, _⟩
            · have hk : ku = a₀ := c.injective h1; rw [hk, sub_self, Fin.val_zero] at hku1; omega
            · have hk : ku = b₀ + 1 := c.injective h1; rw [hk, hb1_val] at hku2; omega
          · rcases Sym2.eq_iff.mp hBC with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [h2]; exact mem_image.mpr ⟨b₀, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
            · rw [h2]; exact h_a1_in
        · -- `r ≠ p₀.1`: ALL FOUR vertices of `r` lie strictly outside `U`!
          exfalso
          obtain ⟨hri_out, hrj_out⟩ := hear r hrQ heq
          have hvd : VertexDisjoint p₀.1 r := hdisj p₀.1 (hQP hr₀_Q) r (hQP hrQ) (Ne.symm heq)
          have hnot_a0 : ∀ x ∈ ({r.i, r.i + 1, r.j, r.j + 1} : Finset (Fin n)), x ≠ a₀ := fun x hx hEq => by
            have ha0_mem : a₀ ∈ ({p₀.1.i, p₀.1.i + 1, p₀.1.j, p₀.1.j + 1} : Finset (Fin n)) := by
              dsimp [a₀, startOf]; cases p₀.2 <;> simp
            exact Finset.disjoint_left.mp hvd ha0_mem (hEq ▸ hx)
          have hout_succ : ∀ z : Fin n, (b₀ - a₀).val < (z - a₀).val → z + 1 ≠ a₀ →
              (b₀ - a₀).val < (z + 1 - a₀).val := by
            intro z hz hne_a0
            have hlt := (z - a₀).isLt
            have hne_last : (z - a₀).val ≠ n - 1 := fun h => hne_a0 (by
              have hfin : z - a₀ + 1 = 0 := Fin.ext (by
                rw [Fin.val_add, h, fin_val_one (by omega), Fin.val_zero]
                have : n - 1 + 1 = n := by omega
                rw [this, Nat.mod_self])
              have := congrArg (a₀ + ·) hfin
              have hL : a₀ + (z - a₀ + 1) = z + 1 := by abel
              rw [hL, add_zero] at this; exact this)
            have : z + 1 - a₀ = (z - a₀) + 1 := by abel
            rw [this, Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          have hri1_out := hout_succ r.i hri_out (hnot_a0 (r.i + 1) (by simp))
          have hrj1_out := hout_succ r.j hrj_out (hnot_a0 (r.j + 1) (by simp))
          simp only [AltRect.blueEdges, AltRect.blue1, AltRect.blue2, hsep_r,
            RectType.blueEdge1, RectType.blueEdge2, mem_insert, mem_singleton] at hre
          rcases hre with h1 | h2
          · rcases Sym2.eq_iff.mp h1 with ⟨ha, _⟩ | ⟨ha, _⟩
            · have hk := c.injective ha; rw [hk] at hku2; omega
            · have hk := c.injective ha; rw [hk] at hku2; omega
          · rcases Sym2.eq_iff.mp h2 with ⟨ha, _⟩ | ⟨ha, _⟩
            · have hk := c.injective ha; rw [hk] at hku2; omega
            · have hk := c.injective ha; rw [hk] at hku2; omega
    -- Walk from `c (a₀ + 1) ∈ U` to `c a₀ ∉ U` in `multiSwitch c Q` is impossible!
    rcases hHam.2.1 (c (a₀ + 1)) (c a₀) with ⟨w⟩
    have hwalk : ∀ {a b : V} (q : (SimpleGraph.fromEdgeSet (multiSwitch c Q : Set (Sym2 V))).Walk a b),
        a ∈ U → b ∈ U := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx; rw [SimpleGraph.fromEdgeSet_adj] at hxy
        exact ih (hno_cross x y hx hxy.1)
    exact h_a0_not (hwalk w h_a1_in)
  · -- Sufficiency: single switch or double switch!
    rintro (⟨r, hrP, htw⟩ | ⟨r₁, hr1P, r₂, hr2P, hne, hint⟩)
    · refine ⟨{r}, singleton_subset_iff.mpr hrP, singleton_nonempty r, ?_⟩
      have hms : multiSwitch c ({r} : Finset (AltRect G c)) = switchRect c r := by
        simp [multiSwitch, switchRect]
      rw [hms]
      exact (single_switch_iff G c hR r).mpr htw
    · cases hk1 : r₁.kind
      · refine ⟨{r₁}, singleton_subset_iff.mpr hr1P, singleton_nonempty r₁, ?_⟩
        have hms : multiSwitch c ({r₁} : Finset (AltRect G c)) = switchRect c r₁ := by
          simp [multiSwitch, switchRect]
        rw [hms]; exact (single_switch_iff G c hR r₁).mpr hk1
      · cases hk2 : r₂.kind
        · refine ⟨{r₂}, singleton_subset_iff.mpr hr2P, singleton_nonempty r₂, ?_⟩
          have hms : multiSwitch c ({r₂} : Finset (AltRect G c)) = switchRect c r₂ := by
            simp [multiSwitch, switchRect]
          rw [hms]; exact (single_switch_iff G c hR r₂).mpr hk2
        · refine ⟨{r₁, r₂}, ?_, by simp,
            (double_switch_interlacing_hamilton G c hR r₁ r₂ (hdisj r₁ hr1P r₂ hr2P hne)
              hint hk1 hk2).1⟩
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption

end DisjointPoolEarLemma

/-! ### Section 6: Explicit Unbounded Odd-Length Shore Family (`L + 9`, Even `L ≥ 6`) -/

section OddShoreFamily

/-- Order `L + 9 = 2 * k + 15` (`L = 2 * k + 6 ≥ 6`, odd and arbitrarily large) of the explicit
odd-shore family. -/
abbrev oddShoreOrder (k : ℕ) : ℕ := 2 * k + 15

instance (k : ℕ) : NeZero (oddShoreOrder k) := ⟨by unfold oddShoreOrder; omega⟩

/-- The four internal red path edge sets on `Fin (2 * k + 15)`:
- `A = 0 - 1 - 2 - 3`
- `B = 4 - 5 - 6 - 7`
- `C = 8 - 9 - ... - (2 * k + 13)` (length `L = 2 * k + 6`)
- singleton `d = 2 * k + 14` (no internal red edge). -/
def oddShoreRedAdj (k : ℕ) (x y : Fin (oddShoreOrder k)) : Prop :=
  (x.1 < 3 ∧ y.1 = x.1 + 1) ∨ (y.1 < 3 ∧ x.1 = y.1 + 1) ∨
  (4 ≤ x.1 ∧ x.1 < 7 ∧ y.1 = x.1 + 1) ∨ (4 ≤ y.1 ∧ y.1 < 7 ∧ x.1 = y.1 + 1) ∨
  (8 ≤ x.1 ∧ x.1 < 2 * k + 13 ∧ y.1 = x.1 + 1) ∨ (8 ≤ y.1 ∧ y.1 < 2 * k + 13 ∧ x.1 = y.1 + 1)

/-- Nat-level forward map of `oddShoreBlueOrder k`. -/
def oddShoreBlueVal (k : ℕ) : ℕ → ℕ
  | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 7
  | 4 => 1 | 5 => 5 | 6 => 3 | 7 => 6
  | t => if t < k + 11 then 8 + 2 * (t - 8)
         else if t < 2 * k + 14 then 9 + 2 * (t - (k + 11))
         else 2 * k + 14

/-- Nat-level inverse map of `oddShoreBlueOrder k`. -/
def oddShoreBlueInvVal (k : ℕ) : ℕ → ℕ
  | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 6
  | 4 => 1 | 5 => 5 | 6 => 7 | 7 => 3
  | v => if v = 2 * k + 14 then 2 * k + 14
         else if v % 2 = 0 then 8 + (v - 8) / 2
         else k + 11 + (v - 9) / 2

private lemma oddShoreBlueVal_lt (k t : ℕ) : oddShoreBlueVal k t < oddShoreOrder k := by
  unfold oddShoreOrder
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [oddShoreBlueVal]
  | t + 8 => simp only [oddShoreBlueVal]; split_ifs <;> omega

private lemma oddShoreBlueInvVal_lt (k v : ℕ) (hv : v < oddShoreOrder k) :
    oddShoreBlueInvVal k v < oddShoreOrder k := by
  unfold oddShoreOrder at hv ⊢
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [oddShoreBlueInvVal]
  | v + 8 => simp only [oddShoreBlueInvVal]; split_ifs <;> omega

private lemma oddShoreBlueInvVal_left (k t : ℕ) (ht : t < oddShoreOrder k) :
    oddShoreBlueInvVal k (oddShoreBlueVal k t) = t := by
  unfold oddShoreOrder at ht
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [oddShoreBlueVal, oddShoreBlueInvVal]
  | t + 8 =>
    have hge8 : ∀ m : ℕ, oddShoreBlueInvVal k (m + 8) =
        if m + 8 = 2 * k + 14 then 2 * k + 14
        else if (m + 8) % 2 = 0 then 8 + m / 2
        else k + 11 + (m + 8 - 9) / 2 := fun m => by
      simp [oddShoreBlueInvVal]
    change oddShoreBlueInvVal k (if t + 8 < k + 11 then 8 + 2 * (t + 8 - 8)
      else if t + 8 < 2 * k + 14 then 9 + 2 * (t + 8 - (k + 11))
      else 2 * k + 14) = t + 8
    split_ifs with hE hO
    · have heq : 8 + 2 * (t + 8 - 8) = (2 * t) + 8 := by omega
      rw [heq, hge8]; split_ifs <;> omega
    · have heq : 9 + 2 * (t + 8 - (k + 11)) = (1 + 2 * (t + 8 - (k + 11))) + 8 := by omega
      rw [heq, hge8]; split_ifs <;> omega
    · have heq : 2 * k + 14 = (2 * k + 6) + 8 := by omega
      rw [heq, hge8]; split_ifs <;> omega

private lemma oddShoreBlueInvVal_right (k v : ℕ) (hv : v < oddShoreOrder k) :
    oddShoreBlueVal k (oddShoreBlueInvVal k v) = v := by
  unfold oddShoreOrder at hv
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [oddShoreBlueVal, oddShoreBlueInvVal]
  | v + 8 =>
    have hge8 : ∀ m : ℕ, oddShoreBlueVal k (m + 8) =
        if m + 8 < k + 11 then 8 + 2 * m
        else if m + 8 < 2 * k + 14 then 9 + 2 * (m + 8 - (k + 11))
        else 2 * k + 14 := fun m => by
      simp [oddShoreBlueVal]
    change oddShoreBlueVal k (if v + 8 = 2 * k + 14 then 2 * k + 14
      else if (v + 8) % 2 = 0 then 8 + (v + 8 - 8) / 2
      else k + 11 + (v + 8 - 9) / 2) = v + 8
    split_ifs with hD hEv
    · have heq : 2 * k + 14 = (2 * k + 6) + 8 := by omega
      rw [heq, hge8]; split_ifs <;> omega
    · have heq : 8 + (v + 8 - 8) / 2 = (v / 2) + 8 := by omega
      rw [heq, hge8]; split_ifs <;> omega
    · have heq : k + 11 + (v + 8 - 9) / 2 = (k + 3 + (v - 1) / 2) + 8 := by omega
      rw [heq, hge8]; split_ifs <;> omega

/-- Explicit blue Hamilton cycle order on `Fin (2 * k + 15)`:
`0, 4, 2, 7, 1, 5, 3, 6`, then all even `C` vertices `8, 10, ..., 2k+12`,
then all odd `C` vertices `9, 11, ..., 2k+13`, then `d = 2k+14`. -/
def oddShoreBlueOrder (k : ℕ) : Fin (oddShoreOrder k) ≃ Fin (oddShoreOrder k) where
  toFun t := ⟨oddShoreBlueVal k t.1, oddShoreBlueVal_lt k t.1⟩
  invFun v := ⟨oddShoreBlueInvVal k v.1, oddShoreBlueInvVal_lt k v.1 v.isLt⟩
  left_inv t := Fin.ext (oddShoreBlueInvVal_left k t.1 t.isLt)
  right_inv v := Fin.ext (oddShoreBlueInvVal_right k v.1 v.isLt)

/-- Every consecutive pair of the blue cycle `oddShoreBlueOrder k` is strictly edge-disjoint from
every internal red path edge (`oddShoreRedAdj k`), for ALL `k : ℕ` (every odd shore order
`2 * k + 15 ≥ 15`). -/
theorem oddShore_blue_disjoint_red (k : ℕ) (t : Fin (oddShoreOrder k)) :
    ¬ oddShoreRedAdj k (oddShoreBlueOrder k t) (oddShoreBlueOrder k (t + 1)) := by
  have ht := t.isLt; unfold oddShoreOrder at ht
  have h1v : (1 : Fin (oddShoreOrder k)).val = 1 := fin_val_one (by unfold oddShoreOrder; omega)
  have hsucc : (t + 1).val = if t.1 = 2 * k + 14 then 0 else t.1 + 1 := by
    split_ifs with hlast
    · rw [Fin.val_add, hlast, h1v]
      have : 2 * k + 14 + 1 = oddShoreOrder k := by unfold oddShoreOrder; omega
      rw [this, Nat.mod_self]
    · rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by unfold oddShoreOrder; omega)]
  unfold oddShoreRedAdj oddShoreBlueOrder
  dsimp only [Equiv.coe_fn_mk]
  rw [hsucc]
  rcases t with ⟨m, hm⟩
  dsimp only at ht ⊢
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [oddShoreBlueVal]
  | 7 =>
    have h8lt : (8 : ℕ) < k + 11 := by omega
    simp [oddShoreBlueVal, h8lt]
  | m + 8 =>
    have hge8 : ∀ r : ℕ, oddShoreBlueVal k (r + 8) =
        if r + 8 < k + 11 then 8 + 2 * r
        else if r + 8 < 2 * k + 14 then 9 + 2 * (r + 8 - (k + 11))
        else 2 * k + 14 := fun r => by simp [oddShoreBlueVal]
    by_cases hlast : m + 8 = 2 * k + 14
    · simp only [hlast, ↓reduceIte]
      rw [show 2 * k + 14 = (2 * k + 6) + 8 by omega, hge8]
      simp only [oddShoreBlueVal]
      split_ifs <;> omega
    · simp only [hlast, ↓reduceIte]
      have hsucc8 : m + 8 + 1 = (m + 1) + 8 := by omega
      rw [hsucc8, hge8 m, hge8 (m + 1)]
      split_ifs <;> omega

/-- Explicit blue edges of the two opposite-sign `A/B` rectangles present in `oddShoreBlueOrder k`:
`(0, 4)`, `(1, 5)`, `(2, 7)`, `(3, 6)`. -/
lemma oddShore_blue_contains_rect_edges (k : ℕ) :
    s((⟨0, by unfold oddShoreOrder; omega⟩ : Fin (oddShoreOrder k)), ⟨4, by unfold oddShoreOrder; omega⟩) ∈
      cycleEdges (oddShoreBlueOrder k) ∧
    s((⟨1, by unfold oddShoreOrder; omega⟩ : Fin (oddShoreOrder k)), ⟨5, by unfold oddShoreOrder; omega⟩) ∈
      cycleEdges (oddShoreBlueOrder k) ∧
    s((⟨2, by unfold oddShoreOrder; omega⟩ : Fin (oddShoreOrder k)), ⟨7, by unfold oddShoreOrder; omega⟩) ∈
      cycleEdges (oddShoreBlueOrder k) ∧
    s((⟨3, by unfold oddShoreOrder; omega⟩ : Fin (oddShoreOrder k)), ⟨6, by unfold oddShoreOrder; omega⟩) ∈
      cycleEdges (oddShoreBlueOrder k) := by
  have h1v : (1 : Fin (oddShoreOrder k)).val = 1 := fin_val_one (by unfold oddShoreOrder; omega)
  have hstep : ∀ m : ℕ, (hm : m + 1 < oddShoreOrder k) →
      (⟨m, by omega⟩ : Fin (oddShoreOrder k)) + 1 = ⟨m + 1, hm⟩ := fun m hm => by
    ext; rw [Fin.val_add, h1v, Nat.mod_eq_of_lt hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine mem_image.mpr ⟨⟨0, by unfold oddShoreOrder; omega⟩, mem_univ _, ?_⟩
    unfold redEdge; rw [hstep 0 (by unfold oddShoreOrder; omega)]
    simp [oddShoreBlueOrder, oddShoreBlueVal]
  · refine mem_image.mpr ⟨⟨4, by unfold oddShoreOrder; omega⟩, mem_univ _, ?_⟩
    unfold redEdge; rw [hstep 4 (by unfold oddShoreOrder; omega)]
    simp [oddShoreBlueOrder, oddShoreBlueVal]
  · refine mem_image.mpr ⟨⟨2, by unfold oddShoreOrder; omega⟩, mem_univ _, ?_⟩
    unfold redEdge; rw [hstep 2 (by unfold oddShoreOrder; omega)]
    simp [oddShoreBlueOrder, oddShoreBlueVal]
  · refine mem_image.mpr ⟨⟨6, by unfold oddShoreOrder; omega⟩, mem_univ _, ?_⟩
    unfold redEdge; rw [hstep 6 (by unfold oddShoreOrder; omega)]
    simp [oddShoreBlueOrder, oddShoreBlueVal]

/-- **Unbounded Odd-Length Shore Family Theorem**:
For EVERY `k : ℕ` (odd shore order `2 * k + 15 = L + 9` with even `L = 2 * k + 6 ≥ 6`) and EVERY
finite simple graph `G` with Hamilton cycle `cycleEdges c` (`c : Fin n ≃ V`) realizing the
`A/B` red paths and the blue cycle of `oddShoreBlueOrder k` on an embedded shore
`φ : Fin (oddShoreOrder k) ↪ V` (with arbitrary orientations `εA, εB : Bool` of paths `A` and `B`
along `c`, and arbitrary opposite shore / port connections):
there exists a second Hamilton cycle `H ≠ cycleEdges c` of `G` preserving every edge of
`cycleEdges c` outside the two `A/B` rectangles (hence preserving ALL 8 cut edges and the entire
opposite shore)! -/
theorem oddShore_realization_second_hamilton {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} [NeZero n] (c : Fin n ≃ V)
    (hR : ∀ i : Fin n, redEdge c i ∈ G.edgeSet)
    (k : ℕ) (φ : Fin (oddShoreOrder k) ↪ V)
    -- Every blue cycle edge of `oddShoreBlueOrder k` is a blue edge of `G` (`G.edgeSet \ cycleEdges c`)!
    (hblue_embed : ∀ t : Fin (oddShoreOrder k),
      s(φ (oddShoreBlueOrder k t), φ (oddShoreBlueOrder k (t + 1))) ∈ G.edgeSet ∧
      s(φ (oddShoreBlueOrder k t), φ (oddShoreBlueOrder k (t + 1))) ∉ cycleEdges c)
    -- Paths `A` (`0-1` and `2-3`) and `B` (`4-5` and `6-7`) appear as red edges on `c` with
    -- orientations `εA, εB : Bool`:
    (εA εB : Bool)
    (iA1 iA2 iB1 iB2 : Fin n)
    (hA1 : if εA then φ ⟨0, by unfold oddShoreOrder; omega⟩ = c iA1 ∧ φ ⟨1, by unfold oddShoreOrder; omega⟩ = c (iA1 + 1)
           else φ ⟨1, by unfold oddShoreOrder; omega⟩ = c iA1 ∧ φ ⟨0, by unfold oddShoreOrder; omega⟩ = c (iA1 + 1))
    (hA2 : if εA then φ ⟨2, by unfold oddShoreOrder; omega⟩ = c iA2 ∧ φ ⟨3, by unfold oddShoreOrder; omega⟩ = c (iA2 + 1)
           else φ ⟨3, by unfold oddShoreOrder; omega⟩ = c iA2 ∧ φ ⟨2, by unfold oddShoreOrder; omega⟩ = c (iA2 + 1))
    (hB1 : if εB then φ ⟨4, by unfold oddShoreOrder; omega⟩ = c iB1 ∧ φ ⟨5, by unfold oddShoreOrder; omega⟩ = c (iB1 + 1)
           else φ ⟨5, by unfold oddShoreOrder; omega⟩ = c iB1 ∧ φ ⟨4, by unfold oddShoreOrder; omega⟩ = c (iB1 + 1))
    (hB2 : if εB then φ ⟨6, by unfold oddShoreOrder; omega⟩ = c iB2 ∧ φ ⟨7, by unfold oddShoreOrder; omega⟩ = c (iB2 + 1)
           else φ ⟨7, by unfold oddShoreOrder; omega⟩ = c iB2 ∧ φ ⟨6, by unfold oddShoreOrder; omega⟩ = c (iB2 + 1)) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ cycleEdges c ∧
      (cycleEdges c \ {redEdge c iA1, redEdge c iB1, redEdge c iA2, redEdge c iB2} ⊆ H) := by
  have h1v : (1 : Fin (oddShoreOrder k)).val = 1 := fin_val_one (by unfold oddShoreOrder; omega)
  have hstep : ∀ m : ℕ, (hm : m + 1 < oddShoreOrder k) →
      (⟨m, by omega⟩ : Fin (oddShoreOrder k)) + 1 = ⟨m + 1, hm⟩ := fun m hm => by
    ext; rw [Fin.val_add, h1v, Nat.mod_eq_of_lt hm]
  have hb04 : s(φ ⟨0, by unfold oddShoreOrder; omega⟩, φ ⟨4, by unfold oddShoreOrder; omega⟩) ∈ G.edgeSet ∧
      s(φ ⟨0, by unfold oddShoreOrder; omega⟩, φ ⟨4, by unfold oddShoreOrder; omega⟩) ∉ cycleEdges c := by
    have h := hblue_embed ⟨0, by unfold oddShoreOrder; omega⟩
    rw [hstep 0 (by unfold oddShoreOrder; omega)] at h
    simpa [oddShoreBlueOrder, oddShoreBlueVal] using h
  have hb15 : s(φ ⟨1, by unfold oddShoreOrder; omega⟩, φ ⟨5, by unfold oddShoreOrder; omega⟩) ∈ G.edgeSet ∧
      s(φ ⟨1, by unfold oddShoreOrder; omega⟩, φ ⟨5, by unfold oddShoreOrder; omega⟩) ∉ cycleEdges c := by
    have h := hblue_embed ⟨4, by unfold oddShoreOrder; omega⟩
    rw [hstep 4 (by unfold oddShoreOrder; omega)] at h
    simpa [oddShoreBlueOrder, oddShoreBlueVal] using h
  have hb27 : s(φ ⟨2, by unfold oddShoreOrder; omega⟩, φ ⟨7, by unfold oddShoreOrder; omega⟩) ∈ G.edgeSet ∧
      s(φ ⟨2, by unfold oddShoreOrder; omega⟩, φ ⟨7, by unfold oddShoreOrder; omega⟩) ∉ cycleEdges c := by
    have h := hblue_embed ⟨2, by unfold oddShoreOrder; omega⟩
    rw [hstep 2 (by unfold oddShoreOrder; omega)] at h
    simpa [oddShoreBlueOrder, oddShoreBlueVal] using h
  have hb36 : s(φ ⟨3, by unfold oddShoreOrder; omega⟩, φ ⟨6, by unfold oddShoreOrder; omega⟩) ∈ G.edgeSet ∧
      s(φ ⟨3, by unfold oddShoreOrder; omega⟩, φ ⟨6, by unfold oddShoreOrder; omega⟩) ∉ cycleEdges c := by
    have h := hblue_embed ⟨6, by unfold oddShoreOrder; omega⟩
    rw [hstep 6 (by unfold oddShoreOrder; omega)] at h
    simpa [oddShoreBlueOrder, oddShoreBlueVal] using h
  -- Helper proving disjointness of red edges from injectivity of `φ` and `c`!
  have hdisj_of_φ : ∀ (p q p' q' : Fin (oddShoreOrder k)) (i j : Fin n) (e1 e2 : Bool),
      p ≠ p' → p ≠ q' → q ≠ p' → q ≠ q' →
      (if e1 then φ p = c i ∧ φ q = c (i + 1) else φ q = c i ∧ φ p = c (i + 1)) →
      (if e2 then φ p' = c j ∧ φ q' = c (j + 1) else φ q' = c j ∧ φ p' = c (j + 1)) →
      i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i := by
    intro p q p' q' i j e1 e2 h1 h2 h3 h4 hd1 hd2
    cases e1 <;> cases e2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd1 hd2
    all_goals
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have hEq : c i = c j := congrArg c h
        rw [← hd1.1, ← hd2.1] at hEq
        have := φ.injective hEq; contradiction
      · have hEq : c (i + 1) = c j := congrArg c h
        rw [← hd1.2, ← hd2.1] at hEq
        have := φ.injective hEq; contradiction
      · have hEq : c (j + 1) = c i := congrArg c h
        rw [← hd2.2, ← hd1.1] at hEq
        have := (φ.injective hEq).symm; contradiction
  let ε : Bool → Bool := fun b => if b then εA else εB
  let r₁ : RefRect G c ε := {
    a := true, b := false, sigma := true
    i := iA1, j := iB1
    hij_disj := hdisj_of_φ ⟨0, by unfold oddShoreOrder; omega⟩ ⟨1, by unfold oddShoreOrder; omega⟩
      ⟨4, by unfold oddShoreOrder; omega⟩ ⟨5, by unfold oddShoreOrder; omega⟩ iA1 iB1 εA εB
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega) hA1 hB1
    u₁ := φ ⟨0, by unfold oddShoreOrder; omega⟩, v₁ := φ ⟨1, by unfold oddShoreOrder; omega⟩
    u₂ := φ ⟨4, by unfold oddShoreOrder; omega⟩, v₂ := φ ⟨5, by unfold oddShoreOrder; omega⟩
    hdir₁ := by simpa [ε] using hA1
    hdir₂ := by simpa [ε] using hB1
    hblue1 := by simpa using hb04.1
    hblue2 := by simpa using hb15.1
    hblue1_not_R := by simpa using hb04.2
    hblue2_not_R := by simpa using hb15.2
  }
  let r₂ : RefRect G c ε := {
    a := true, b := false, sigma := false
    i := iA2, j := iB2
    hij_disj := hdisj_of_φ ⟨2, by unfold oddShoreOrder; omega⟩ ⟨3, by unfold oddShoreOrder; omega⟩
      ⟨6, by unfold oddShoreOrder; omega⟩ ⟨7, by unfold oddShoreOrder; omega⟩ iA2 iB2 εA εB
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega) hA2 hB2
    u₁ := φ ⟨2, by unfold oddShoreOrder; omega⟩, v₁ := φ ⟨3, by unfold oddShoreOrder; omega⟩
    u₂ := φ ⟨6, by unfold oddShoreOrder; omega⟩, v₂ := φ ⟨7, by unfold oddShoreOrder; omega⟩
    hdir₁ := by simpa [ε] using hA2
    hdir₂ := by simpa [ε] using hB2
    hblue1 := by simpa using hb27.1
    hblue2 := by simpa using hb36.1
    hblue1_not_R := by simpa using hb27.2
    hblue2_not_R := by simpa using hb36.2
  }
  obtain ⟨r, hr12, hHam, hne, hpres⟩ :=
    opposite_sign_pair_second_hamilton G c hR ε r₁ r₂ rfl rfl (by decide : (true : Bool) ≠ false)
  refine ⟨switchRect c r.toAltRect, hHam, hne, ?_⟩
  rcases hr12 with rfl | rfl
  · exact (sdiff_subset_sdiff Subset.rfl (by
      intro x hx; simp only [RefRect.toAltRect, AltRect.redEdges, r₁, mem_insert, mem_singleton] at hx ⊢
      tauto)).trans hpres
  · exact (sdiff_subset_sdiff Subset.rfl (by
      intro x hx; simp only [RefRect.toAltRect, AltRect.redEdges, r₂, mem_insert, mem_singleton] at hx ⊢
      tauto)).trans hpres

end OddShoreFamily

end EightCutRectangles

end Sheehan
