import MathProofs.Sheehan.SixCut
import Mathlib.Tactic.FinCases

/-!
# Eight-Cut Two-Cycle Parity Reduction, Thomason Split Laws, and Splicing

This module formalizes the complete graph-theoretic reduction of `sheehan-eight-support.md`
unconditionally on finite simple 4-regular graphs `SimpleGraph V` (coincident cut-edge endpoints
allowed). The resulting finite obstruction is ruled out in `EightCutCert.Unsat` by
`eightCutParityModel_isEmpty`. The reduction has four parts.

1. **Canonical 8-port relabeling (`exists_perm_canonical_fin8`)**: any connected pair `(μ, ν)` of
   perfect matchings on `Fin 8` conjugates by a permutation `σ : Equiv.Perm (Fin 8)` to
   `P_canon8 = 01|23|45|67` and `Q_canon8 = 07|12|34|56`.
2. **Local closure & Thomason split-parity identities**: on any 4-regular 8-port side multigraph
   `(G, p)` with `|V| ≥ 3` and any loop-free artificial completion `M : PerfMatch 8`,
   - `closureParity8_of_not_loopFree`: non-loop-free matchings automatically have `A(M) = false`;
   - `all4Decomps_odd_iff_closureParity8`: `A(M)` equals the parity of unordered Hamilton decompositions
     of `completeSide G p M` keeping all 4 artificial edges in one cycle;
   - `eightCut_split_parity_pair`: `A(M) ⊕ s_{e₁} ⊕ s_{e₂} ⊕ y_{e₁,e₂} = false` from
     `Multigraph.thomason_even_same`;
   - `eightCut_split_parity_sum_s`: `s_{e₁} ⊕ s_{e₂} ⊕ s_{e₃} ⊕ s_{e₄} = false`.
3. **Literal 1-path & 2-path extraction and global 2- and 4-crossing splicing**:
   - `singletonSplit_nonempty_implies_support`: nonzero `s_e` implies literal singleton support (a
     spanning 1-path cover on the two ports of `e` whose complement is a spanning 3-path cover on
     the other 6 ports);
   - `twoTwoSplit_nonempty_implies_twoCover`: nonzero `y_{e₁,e₂}` implies a spanning 2-path cover on
     the 4-label block of `{e₁, e₂}` with matching `μ ≠ M_L`;
   - `eightCut_twoCrossing_splice` and `eightCut_fourCrossing_splice`: literal Hamilton cycles
     crossing the cut in 2 or 4 edges;
   - `eightCut_complement_implies_other_side`: disjointness of singleton supports when no 2-crossing
     Hamilton cycle exists, reducing the complement criterion to the primal side criterion.
4. **Graph-to-parity reduction and conditional bridge**:
   - `eightCut_parity_model_from_sideY`: establishes reference filtering and the bilinear GF(2)
     pairing identity `x_X^T H x_Y = 1` when `R` is the unique all-8 Hamilton cycle;
   - `eightCut_to_parity_model`: unconditionally constructs a witness of `EightCutParityModel` from
     any counterexample to the 8-cut support / complement-support theorem;
   - `eightCut_support_second_hamilton_of_unsat`: conditional bridge yielding a second Hamilton
     cycle using 2, 4, or 8 cut edges from `IsEmpty EightCutParityModel`.
-/

open Finset
open scoped Classical

namespace Sheehan

namespace EightCutParity

/-! ### Section 1: Canonical 8-Port Matchings and Relabeling -/

/-- Canonical reference matching `P = 01|23|45|67` on `Fin 8`. -/
def P_canon8 : PerfMatch 8 where
  mate := fun i => match i.1 with
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | _ => 6
  invol := by decide
  ne_self := by decide

/-- Canonical opposite reference matching `Q = 07|12|34|56` on `Fin 8`. -/
def Q_canon8 : PerfMatch 8 where
  mate := fun i => match i.1 with
    | 0 => 7 | 7 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 6 | _ => 5
  invol := by decide
  ne_self := by decide

lemma matchConnected_canon8 : PerfMatch.MatchConnected P_canon8 Q_canon8 := by
  have hstep : ∀ i : Fin 8, (PerfMatch.unionGraph P_canon8 Q_canon8).Adj i (i + 1) := by
    intro i; fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hreach0 : ∀ k : Fin 8, (PerfMatch.unionGraph P_canon8 Q_canon8).Reachable 0 k := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact .refl _
    | succ m ih =>
      have hm : m < 8 := by omega
      have hsucc : (⟨m, hm⟩ : Fin 8) + 1 = ⟨m + 1, hk⟩ := by
        ext; change (m + 1 % 8) % 8 = m + 1; omega
      exact (ih hm).trans (hsucc ▸ SimpleGraph.Adj.reachable (hstep ⟨m, hm⟩))
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩

/-- All 28 unordered non-diagonal pairs on `Fin 8`. -/
def allPairs8 : Finset (Sym2 (Fin 8)) :=
  univ.filter fun e => ¬ e.IsDiag

lemma card_allPairs8 : allPairs8.card = 28 := by decide

lemma perfMatch8_pairs_subset_allPairs8 (M : PerfMatch 8) : M.pairs ⊆ allPairs8 := by
  intro e he
  rcases mem_image.mp he with ⟨i, _, rfl⟩
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [Sym2.mk_isDiag_iff]; exact (M.ne_self i).symm

/-- Predicate asserting that an edge set on `Fin 8` contains at least one perfect matching. -/
def HasPerfMatch8 (E : Finset (Sym2 (Fin 8))) : Prop :=
  ∃ M : PerfMatch 8, M.pairs ⊆ E

/-- Alternating orbit walk starting at `0` along `μ`, `ν`, `μ`, `ν`, ... -/
private def altWalk8 (μ ν : PerfMatch 8) : ℕ → Fin 8
  | 0 => 0
  | k + 1 => if k % 2 = 0 then μ.mate (altWalk8 μ ν k) else ν.mate (altWalk8 μ ν k)

private lemma altWalk8_even (μ ν : PerfMatch 8) (k : ℕ) (hk : k % 2 = 0) :
    altWalk8 μ ν (k + 1) = μ.mate (altWalk8 μ ν k) := by
  simp [altWalk8, hk]

private lemma altWalk8_odd (μ ν : PerfMatch 8) (k : ℕ) (hk : k % 2 = 1) :
    altWalk8 μ ν (k + 1) = ν.mate (altWalk8 μ ν k) := by
  have hne : k % 2 ≠ 0 := by omega
  simp [altWalk8, hne]

private lemma not_closed_proper_fin8 {μ ν : PerfMatch 8} (hconn : PerfMatch.MatchConnected μ ν)
    (S : Finset (Fin 8)) (hne : S.Nonempty) (hlt : S.card < 8)
    (hμ : ∀ x ∈ S, μ.mate x ∈ S) (hν : ∀ x ∈ S, ν.mate x ∈ S) : False := by
  obtain ⟨x, hx⟩ := hne
  have hcompl_ne : Sᶜ.Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨y, hy⟩ := hcompl_ne
  rcases hconn x y with ⟨w⟩
  have hwalk : ∀ {a b : Fin 8} (q : (PerfMatch.unionGraph μ ν).Walk a b), a ∈ S → b ∈ S := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons u v z huv _ ih =>
      intro hu
      apply ih
      rcases huv with rfl | rfl
      · exact hμ u hu
      · exact hν u hu
  exact (mem_compl.mp hy) (hwalk w hx)

/-- **Canonical 8-port relabeling**: any connected pair `(μ, ν)` of perfect matchings on `Fin 8`
conjugates by a permutation `σ : Equiv.Perm (Fin 8)` to `(P_canon8, Q_canon8)`. -/
theorem exists_perm_canonical_fin8 {μ ν : PerfMatch 8} (hconn : PerfMatch.MatchConnected μ ν) :
    ∃ σ : Equiv.Perm (Fin 8), μ.permute σ = P_canon8 ∧ ν.permute σ = Q_canon8 := by
  let a : ℕ → Fin 8 := altWalk8 μ ν
  have hstep_even : ∀ n : ℕ, n % 2 = 0 → a (n + 1) = μ.mate (a n) := altWalk8_even μ ν
  have hstep_odd : ∀ n : ℕ, n % 2 = 1 → a (n + 1) = ν.mate (a n) := altWalk8_odd μ ν
  -- Helper: if `a (k + 2*t) = a k` with `t ∈ {1, 2, 3}`, then `{a k, ..., a (k + 2*t - 1)}`
  -- is a proper nonempty `(μ, ν)`-closed set of cardinality `≤ 2*t < 8`, contradicting `hconn`!
  have hno_even_cycle : ∀ (k t : ℕ), 1 ≤ t → t ≤ 3 → a (k + 2 * t) ≠ a k := by
    intro k t ht1 ht3 hloop
    let S : Finset (Fin 8) := (Finset.range (2 * t)).image fun r => a (k + r)
    have hSne : S.Nonempty := ⟨a k, mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩⟩
    have hSlt : S.card < 8 := by
      calc S.card ≤ (Finset.range (2 * t)).card := card_image_le
      _ = 2 * t := card_range (2 * t)
      _ < 8 := by omega
    -- Show `S` is closed under both `μ` and `ν`!
    have hμS : ∀ x ∈ S, μ.mate x ∈ S := by
      intro x hx
      rcases mem_image.mp hx with ⟨r, hr, rfl⟩
      rw [mem_range] at hr
      by_cases hp : (k + r) % 2 = 0
      · -- `μ (a (k + r)) = a (k + r + 1)`
        have hstep : μ.mate (a (k + r)) = a (k + (r + 1)) := by
          rw [show k + (r + 1) = (k + r) + 1 by omega, hstep_even (k + r) hp]
        rw [hstep]
        by_cases hlast : r + 1 = 2 * t
        · rw [hlast, hloop]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
        · exact mem_image.mpr ⟨r + 1, mem_range.mpr (by omega), rfl⟩
      · -- `(k + r)` odd: `a (k + r) = μ (a (k + r - 1))`, so `μ (a (k + r)) = a (k + r - 1)`!
        by_cases hr0 : r = 0
        · subst hr0
          have hev : (k + (2 * t - 1)) % 2 = 0 := by omega
          have hstep : a (k + 2 * t) = μ.mate (a (k + (2 * t - 1))) := by
            rw [show k + 2 * t = (k + (2 * t - 1)) + 1 by omega, hstep_even _ hev]
          have hinv : μ.mate (a k) = a (k + (2 * t - 1)) := by
            rw [← hloop, hstep, μ.invol]
          rw [add_zero, hinv]
          exact mem_image.mpr ⟨2 * t - 1, mem_range.mpr (by omega), rfl⟩
        · have hev : (k + (r - 1)) % 2 = 0 := by omega
          have hstep : a (k + r) = μ.mate (a (k + (r - 1))) := by
            rw [show k + r = (k + (r - 1)) + 1 by omega, hstep_even _ hev]
          have hinv : μ.mate (a (k + r)) = a (k + (r - 1)) := by rw [hstep, μ.invol]
          rw [hinv]
          exact mem_image.mpr ⟨r - 1, mem_range.mpr (by omega), rfl⟩
    have hνS : ∀ x ∈ S, ν.mate x ∈ S := by
      intro x hx
      rcases mem_image.mp hx with ⟨r, hr, rfl⟩
      rw [mem_range] at hr
      by_cases hp : (k + r) % 2 = 1
      · have hstep : ν.mate (a (k + r)) = a (k + (r + 1)) := by
          rw [show k + (r + 1) = (k + r) + 1 by omega, hstep_odd (k + r) hp]
        rw [hstep]
        by_cases hlast : r + 1 = 2 * t
        · rw [hlast, hloop]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
        · exact mem_image.mpr ⟨r + 1, mem_range.mpr (by omega), rfl⟩
      · by_cases hr0 : r = 0
        · subst hr0
          have hodd : (k + (2 * t - 1)) % 2 = 1 := by omega
          have hstep : a (k + 2 * t) = ν.mate (a (k + (2 * t - 1))) := by
            rw [show k + 2 * t = (k + (2 * t - 1)) + 1 by omega, hstep_odd _ hodd]
          have hinv : ν.mate (a k) = a (k + (2 * t - 1)) := by
            rw [← hloop, hstep, ν.invol]
          rw [add_zero, hinv]
          exact mem_image.mpr ⟨2 * t - 1, mem_range.mpr (by omega), rfl⟩
        · have hodd : (k + (r - 1)) % 2 = 1 := by omega
          have hstep : a (k + r) = ν.mate (a (k + (r - 1))) := by
            rw [show k + r = (k + (r - 1)) + 1 by omega, hstep_odd _ hodd]
          have hinv : ν.mate (a (k + r)) = a (k + (r - 1)) := by rw [hstep, ν.invol]
          rw [hinv]
          exact mem_image.mpr ⟨r - 1, mem_range.mpr (by omega), rfl⟩
    exact not_closed_proper_fin8 hconn S hSne hSlt hμS hνS
  -- Deduce `a i ≠ a j` for all `0 ≤ i < j < 8` by strong induction on `d = j - i`!
  have hdist_ne : ∀ d : ℕ, 1 ≤ d → d ≤ 7 → ∀ i : ℕ, a i ≠ a (i + d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd1 hd7 i heq
      by_cases heven : d % 2 = 0
      · have hle : d / 2 ≤ 3 := by omega
        have hge : 1 ≤ d / 2 := by omega
        have hd_eq : d = 2 * (d / 2) := by omega
        rw [hd_eq] at heq
        exact hno_even_cycle i (d / 2) hge hle heq.symm
      · by_cases hd1' : d = 1
        · subst hd1'
          by_cases hip : i % 2 = 0
          · rw [hstep_even i hip] at heq; exact μ.ne_self (a i) heq.symm
          · rw [hstep_odd i (by omega)] at heq; exact ν.ne_self (a i) heq.symm
        · -- `d ∈ {3, 5, 7}`: shift both endpoints inward by 1 step!
          have hd2_ge : 1 ≤ d - 2 := by omega
          have hd2_lt : d - 2 < d := by omega
          have hd2_le : d - 2 ≤ 7 := by omega
          have hidx : i + d = (i + 1 + (d - 2)) + 1 := by omega
          by_cases hip : i % 2 = 0
          · have hp2 : (i + 1 + (d - 2)) % 2 = 0 := by omega
            have hL : μ.mate (a i) = a (i + 1) := (hstep_even i hip).symm
            have hR : μ.mate (a (i + d)) = a (i + 1 + (d - 2)) := by
              rw [hidx, hstep_even _ hp2, μ.invol]
            have hEq' : a (i + 1) = a (i + 1 + (d - 2)) := by rw [← hL, ← hR, heq]
            exact ih (d - 2) hd2_lt hd2_ge hd2_le (i + 1) hEq'
          · have hp2 : (i + 1 + (d - 2)) % 2 = 1 := by omega
            have hL : ν.mate (a i) = a (i + 1) := (hstep_odd i (by omega)).symm
            have hR : ν.mate (a (i + d)) = a (i + 1 + (d - 2)) := by
              rw [hidx, hstep_odd _ hp2, ν.invol]
            have hEq' : a (i + 1) = a (i + 1 + (d - 2)) := by rw [← hL, ← hR, heq]
            exact ih (d - 2) hd2_lt hd2_ge hd2_le (i + 1) hEq'
  -- Thus `f : Fin 8 → Fin 8 := fun k => a k.1` is injective, hence a bijection!
  let f : Fin 8 → Fin 8 := fun k => a k.1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hval : x.1 ≠ y.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have := hdist_ne (y.1 - x.1) (by omega) (by omega) x.1
      rw [show x.1 + (y.1 - x.1) = y.1 by omega] at this
      exact this hxy
    · have := hdist_ne (x.1 - y.1) (by omega) (by omega) y.1
      rw [show y.1 + (x.1 - y.1) = x.1 by omega] at this
      exact this hxy.symm
  let e : Equiv.Perm (Fin 8) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  -- Verify `μ` and `ν` on `f 0 .. f 7`, including `ν (f 7) = f 0`!
  have hμ0 : μ.mate (f 0) = f 1 := (altWalk8_even μ ν 0 rfl).symm
  have hν1 : ν.mate (f 1) = f 2 := (altWalk8_odd μ ν 1 rfl).symm
  have hμ2 : μ.mate (f 2) = f 3 := (altWalk8_even μ ν 2 rfl).symm
  have hν3 : ν.mate (f 3) = f 4 := (altWalk8_odd μ ν 3 rfl).symm
  have hμ4 : μ.mate (f 4) = f 5 := (altWalk8_even μ ν 4 rfl).symm
  have hν5 : ν.mate (f 5) = f 6 := (altWalk8_odd μ ν 5 rfl).symm
  have hμ6 : μ.mate (f 6) = f 7 := (altWalk8_even μ ν 6 rfl).symm
  have hν7 : ν.mate (f 7) = f 0 := by
    obtain ⟨k, hk⟩ := e.surjective (ν.mate (f 7))
    change f k = ν.mate (f 7) at hk
    have hk0 : k = 0 := by
      fin_cases k
      · rfl
      · exfalso; change f 1 = ν.mate (f 7) at hk
        have := congrArg ν.mate hk; rw [hν1, ν.invol] at this; exact absurd (hf_inj this) (by decide)
      · exfalso; change f 2 = ν.mate (f 7) at hk
        have := congrArg ν.mate hk; rw [← hν1, ν.invol, ν.invol] at this; exact absurd (hf_inj this) (by decide)
      · exfalso; change f 3 = ν.mate (f 7) at hk
        have := congrArg ν.mate hk; rw [hν3, ν.invol] at this; exact absurd (hf_inj this) (by decide)
      · exfalso; change f 4 = ν.mate (f 7) at hk
        have := congrArg ν.mate hk; rw [← hν3, ν.invol, ν.invol] at this; exact absurd (hf_inj this) (by decide)
      · exfalso; change f 5 = ν.mate (f 7) at hk
        have := congrArg ν.mate hk; rw [hν5, ν.invol] at this; exact absurd (hf_inj this) (by decide)
      · exfalso; change f 6 = ν.mate (f 7) at hk
        have := congrArg ν.mate hk; rw [← hν5, ν.invol, ν.invol] at this; exact absurd (hf_inj this) (by decide)
      · exfalso; exact ν.ne_self (f 7) hk.symm
    rw [← hk, hk0]
  refine ⟨e.symm, ?_, ?_⟩
  · apply PerfMatch.ext; funext i
    apply e.injective
    simp only [PerfMatch.permute, Equiv.symm_symm, Equiv.apply_symm_apply]
    change μ.mate (f i) = f (P_canon8.mate i)
    fin_cases i
    · exact hμ0
    · change μ.mate (f 1) = f 0; rw [← hμ0, μ.invol]
    · exact hμ2
    · change μ.mate (f 3) = f 2; rw [← hμ2, μ.invol]
    · exact hμ4
    · change μ.mate (f 5) = f 4; rw [← hμ4, μ.invol]
    · exact hμ6
    · change μ.mate (f 7) = f 6; rw [← hμ6, μ.invol]
  · apply PerfMatch.ext; funext i
    apply e.injective
    simp only [PerfMatch.permute, Equiv.symm_symm, Equiv.apply_symm_apply]
    change ν.mate (f i) = f (Q_canon8.mate i)
    fin_cases i
    · change ν.mate (f 0) = f 7; rw [← hν7, ν.invol]
    · exact hν1
    · change ν.mate (f 2) = f 1; rw [← hν1, ν.invol]
    · exact hν3
    · change ν.mate (f 4) = f 3; rw [← hν3, ν.invol]
    · exact hν5
    · change ν.mate (f 6) = f 5; rw [← hν5, ν.invol]
    · exact hν7

/-! ### Section 2: Local 8-Cut Parities, Thomason Split Laws, and Cover Extraction -/

section LocalEightCut

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Local parity `x[μ] ∈ F₂` of unordered decompositions of `(G, p)` into an internal Hamilton
cycle `Sᶜ` and a spanning 4-path cover `S` with matching `μ : PerfMatch 8`. -/
noncomputable def sideParity8 (G : Multigraph V E) (p : Fin 8 → V) (μ : PerfMatch 8) : Bool :=
  decide (Odd (univ.filter fun S : Finset E =>
    G.IsPathCover (m := 4) p μ S ∧ G.IsHamiltonCycle Sᶜ).card)

/-- Closure parity `A[M] = (H x)[M] ∈ F₂` for `M : PerfMatch 8`. -/
noncomputable def closureParity8 (G : Multigraph V E) (p : Fin 8 → V) (M : PerfMatch 8) : Bool :=
  decide (Odd (univ.filter fun μ : PerfMatch 8 =>
    PerfMatch.MatchConnected μ M ∧ sideParity8 G p μ = true).card)

/-- **Loop-free zero lemma**: if `M` pairs two colocated ports (`¬ IsLoopFree p M`), then every
realizable 4-path cover has disconnected union with `M`, so `closureParity8 G p M = false`. -/
theorem closureParity8_of_not_loopFree (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) (hnlf : ¬ Multigraph.IsLoopFree p M) :
    closureParity8 G p M = false := by
  unfold closureParity8
  rw [decide_eq_false_iff_not]
  have hempty : (univ.filter fun μ : PerfMatch 8 =>
      PerfMatch.MatchConnected μ M ∧ sideParity8 G p μ = true) = ∅ := by
    rw [filter_eq_empty_iff]
    intro μ _ ⟨hconn, hpar⟩
    unfold Multigraph.IsLoopFree at hnlf
    push Not at hnlf
    obtain ⟨i, hi_eq⟩ := hnlf
    unfold sideParity8 at hpar
    have hodd := of_decide_eq_true hpar
    obtain ⟨S, hS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hodd; exact Nat.not_odd_zero hodd)
    have hP : G.IsPathCover (m := 4) p μ S := (mem_filter.mp hS).2.1
    have hμ_eq : μ.mate i = M.mate i := hP.pair_of_coincident (M.ne_self i).symm hi_eq
    have hμ_back : μ.mate (M.mate i) = i := by rw [← hμ_eq, μ.invol]
    let S2 : Finset (Fin 8) := {i, M.mate i}
    have hSne : S2.Nonempty := ⟨i, by simp [S2]⟩
    have hSlt : S2.card < 8 := by
      have := card_pair (M.ne_self i).symm
      change S2.card = 2 at this; omega
    refine not_closed_proper_fin8 hconn S2 hSne hSlt ?_ ?_
    · intro x hx; simp only [S2, mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inr hμ_eq
      · exact Or.inl hμ_back
    · intro x hx; simp only [S2, mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (M.invol i)
  rw [hempty, card_empty]; simp

/-- Unordered Hamilton decompositions of `completeSide G p M hlf` keeping all 4 artificial edges in
one Hamilton cycle. -/
noncomputable def all4Decomps (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) (hlf : Multigraph.IsLoopFree p M) :
    Finset (Sym2 (Finset (Sum E {e : Sym2 (Fin 8) // e ∈ M.pairs}))) :=
  let G_M := G.completeSide (m := 4) p M hlf
  let S_art : Finset (Sum E {e : Sym2 (Fin 8) // e ∈ M.pairs}) :=
    (univ : Finset {e : Sym2 (Fin 8) // e ∈ M.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩
  univ.filter fun D => G_M.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ S_art ⊆ C₁

/-- Unordered Hamilton decompositions of `completeSide G p M hlf` with artificial edge `e` alone
on one Hamilton cycle and the other 3 artificial edges on the other cycle. -/
noncomputable def singletonSplitDecomps (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) (hlf : Multigraph.IsLoopFree p M)
    (e : {e : Sym2 (Fin 8) // e ∈ M.pairs}) :
    Finset (Sym2 (Finset (Sum E {e : Sym2 (Fin 8) // e ∈ M.pairs}))) :=
  let G_M := G.completeSide (m := 4) p M hlf
  univ.filter fun D => G_M.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧
    Sum.inr e ∈ C₂ ∧ ∀ a : {e : Sym2 (Fin 8) // e ∈ M.pairs}, a ≠ e → Sum.inr a ∈ C₁

/-- Unordered Hamilton decompositions of `completeSide G p M hlf` splitting the 4 artificial edges
2+2 with `{e₁, e₂}` on one Hamilton cycle and the remaining 2 artificial edges on the other. -/
noncomputable def twoTwoSplitDecomps (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) (hlf : Multigraph.IsLoopFree p M)
    (e₁ e₂ : {e : Sym2 (Fin 8) // e ∈ M.pairs}) :
    Finset (Sym2 (Finset (Sum E {e : Sym2 (Fin 8) // e ∈ M.pairs}))) :=
  let G_M := G.completeSide (m := 4) p M hlf
  univ.filter fun D => G_M.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧
    Sum.inr e₁ ∈ C₁ ∧ Sum.inr e₂ ∈ C₁ ∧
    ∀ a : {e : Sym2 (Fin 8) // e ∈ M.pairs}, a ≠ e₁ → a ≠ e₂ → Sum.inr a ∈ C₂

/-- Exact parity correspondence: for any loop-free completion `M : PerfMatch 8`,
`Odd (all4Decomps G p M hlf).card ↔ closureParity8 G p M = true`. -/
theorem all4Decomps_odd_iff_closureParity8 (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) (hlf : Multigraph.IsLoopFree p M) :
    Odd (all4Decomps G p M hlf).card ↔ closureParity8 G p M = true := by
  let G_M := G.completeSide (m := 4) p M hlf
  let S_art : Finset (Sum E {e : Sym2 (Fin 8) // e ∈ M.pairs}) :=
    (univ : Finset {e : Sym2 (Fin 8) // e ∈ M.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩
  let fiber (μ : PerfMatch 8) : Finset (Finset E) :=
    univ.filter fun S : Finset E => G.IsPathCover (m := 4) p μ S ∧ G.IsHamiltonCycle Sᶜ
  have hcard_eq : (all4Decomps G p M hlf).card =
      ∑ μ ∈ univ.filter (fun μ : PerfMatch 8 => PerfMatch.MatchConnected μ M), (fiber μ).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun D hD =>
        let h2 := (mem_filter.mp hD).2
        let C₁ := Classical.choose h2.2
        let S : Finset E := univ.filter fun e => Sum.inl e ∈ C₁
        have hC₁_ham : G_M.IsHamiltonCycle C₁ := by
          obtain ⟨C₂, hEq, _⟩ := Classical.choose_spec h2.2
          have hord : G_M.IsOrderedHamDecomp C₁ C₂ := by
            have hh : G_M.IsHamDecomp D := h2.1
            rw [hEq] at hh; exact hh
          exact hord.2.2.1
        have hC₁_eq : C₁ = S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S_art := by
          obtain ⟨C₂, _, hsubA⟩ := Classical.choose_spec h2.2
          ext g; rcases g with e | a
          · simp [S, S_art]
          · simp only [S, S_art, mem_union, mem_map, Function.Embedding.coeFn_mk, reduceCtorEq,
              and_false, exists_false, false_or, mem_univ, true_and, Sum.inr.injEq]
            exact iff_of_true (hsubA (mem_map.mpr ⟨a, mem_univ a, rfl⟩)) ⟨a, rfl⟩
        have hex : ∃ μ : PerfMatch 8, G.IsPathCover (m := 4) p μ S ∧ PerfMatch.MatchConnected μ M :=
          (G.completeSide_isHamiltonCycle_iff (m := 4) (by omega) p M hlf S).mp (hC₁_eq ▸ hC₁_ham)
        ⟨Classical.choose hex, S⟩)
      ?_ ?_ ?_
    · intro D hD
      dsimp only
      set h2 := (mem_filter.mp hD).2
      set C₁ := Classical.choose h2.2
      obtain ⟨C₂, hEq, hsubA⟩ := Classical.choose_spec h2.2
      have hord : G_M.IsOrderedHamDecomp C₁ C₂ := by
        have hh : G_M.IsHamDecomp D := h2.1
        rw [hEq] at hh; exact hh
      set S : Finset E := univ.filter fun e => Sum.inl e ∈ C₁
      have hC₁_eq : C₁ = S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S_art := by
        ext g; rcases g with e | a
        · simp [S, S_art]
        · simp only [S, S_art, mem_union, mem_map, Function.Embedding.coeFn_mk, reduceCtorEq,
            and_false, exists_false, false_or, mem_univ, true_and, Sum.inr.injEq]
          exact iff_of_true (hsubA (mem_map.mpr ⟨a, mem_univ a, rfl⟩)) ⟨a, rfl⟩
      have hC₂_eq : C₂ = Sᶜ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext g; rcases g with e | a
        · simp only [mem_map, mem_compl, S, mem_filter, mem_univ, true_and,
            Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
          exact ⟨fun he2 he1 => Finset.disjoint_left.mp hord.1 he1 he2,
                 fun hne => (mem_union.mp (hord.2.1.symm ▸ mem_univ (Sum.inl e))).resolve_left hne⟩
        · simp only [mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
            iff_false]
          exact fun hmem => Finset.disjoint_left.mp hord.1
            (hsubA (mem_map.mpr ⟨a, mem_univ a, rfl⟩)) hmem
      have hSc_ham : G.IsHamiltonCycle Sᶜ := by
        have hC₂ := hord.2.2.2
        rw [hC₂_eq] at hC₂
        refine ⟨?_, fun v => by rw [← G.deg_completeSide_internal (m := 4) p M hlf Sᶜ v]; exact hC₂.2 v⟩
        have : Nonempty V := hC₂.1.nonempty
        refine SimpleGraph.Connected.mk fun u v => ?_
        rcases hC₂.1 u v with ⟨w⟩
        induction w with
        | nil => exact .refl _
        | @cons x y z hxy _ ih =>
          obtain ⟨g, hg, hgend⟩ := (G_M.adj_toSimpleGraph_iff _ x y).mp hxy
          rcases mem_map.mp hg with ⟨e, heSc, rfl⟩
          have hstep : (G.toSimpleGraph Sᶜ).Adj x y := ⟨e, heSc, hgend⟩
          exact hstep.reachable.trans ih
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_, hSc_ham⟩⟩
      · exact (Classical.choose_spec
          ((G.completeSide_isHamiltonCycle_iff (m := 4) (by omega) p M hlf S).mp (hC₁_eq ▸ hord.2.2.1))).2
      · exact (Classical.choose_spec
          ((G.completeSide_isHamiltonCycle_iff (m := 4) (by omega) p M hlf S).mp (hC₁_eq ▸ hord.2.2.1))).1
    · intro D₁ hD₁ D₂ hD₂ hEq
      have hS_eq : (univ.filter fun e : E => Sum.inl e ∈ Classical.choose (mem_filter.mp hD₁).2.2) =
          (univ.filter fun e : E => Sum.inl e ∈ Classical.choose (mem_filter.mp hD₂).2.2) :=
        eq_of_heq (Sigma.mk.inj hEq).2
      obtain ⟨C₂₁, hD1eq, hsub1⟩ := Classical.choose_spec (mem_filter.mp hD₁).2.2
      obtain ⟨C₂₂, hD2eq, hsub2⟩ := Classical.choose_spec (mem_filter.mp hD₂).2.2
      have hord1 : G_M.IsOrderedHamDecomp (Classical.choose (mem_filter.mp hD₁).2.2) C₂₁ := by
        have hh : G_M.IsHamDecomp D₁ := (mem_filter.mp hD₁).2.1
        rw [hD1eq] at hh; exact hh
      have hord2 : G_M.IsOrderedHamDecomp (Classical.choose (mem_filter.mp hD₂).2.2) C₂₂ := by
        have hh : G_M.IsHamDecomp D₂ := (mem_filter.mp hD₂).2.1
        rw [hD2eq] at hh; exact hh
      have hC1_eq : Classical.choose (mem_filter.mp hD₁).2.2 = Classical.choose (mem_filter.mp hD₂).2.2 := by
        ext g; rcases g with e | a
        · have := Finset.ext_iff.mp hS_eq e; simpa using this
        · exact iff_of_true (hsub1 (mem_map.mpr ⟨a, mem_univ a, rfl⟩))
            (hsub2 (mem_map.mpr ⟨a, mem_univ a, rfl⟩))
      have hC2_eq : C₂₁ = C₂₂ := by
        ext g
        have h1 : g ∈ C₂₁ ↔ g ∉ Classical.choose (mem_filter.mp hD₁).2.2 :=
          ⟨fun hm h => Finset.disjoint_left.mp hord1.1 h hm,
           fun hn => (mem_union.mp (hord1.2.1.symm ▸ mem_univ g)).resolve_left hn⟩
        have h2 : g ∈ C₂₂ ↔ g ∉ Classical.choose (mem_filter.mp hD₂).2.2 :=
          ⟨fun hm h => Finset.disjoint_left.mp hord2.1 h hm,
           fun hn => (mem_union.mp (hord2.2.1.symm ▸ mem_univ g)).resolve_left hn⟩
        rw [h1, h2, hC1_eq]
      rw [hD1eq, hD2eq, hC1_eq, hC2_eq]
    · intro ⟨μ, S⟩ hmem
      rcases mem_sigma.mp hmem with ⟨hμ, hS⟩
      have hconn : PerfMatch.MatchConnected μ M := (mem_filter.mp hμ).2
      rcases (mem_filter.mp hS).2 with ⟨hP, hSc⟩
      let C₁ := S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S_art
      let C₂ : Finset (Sum E {e : Sym2 (Fin 8) // e ∈ M.pairs}) := Sᶜ.map ⟨Sum.inl, Sum.inl_injective⟩
      have hC₁_ham : G_M.IsHamiltonCycle C₁ :=
        (G.completeSide_isHamiltonCycle_iff (m := 4) (by omega) p M hlf S).mpr ⟨μ, hP, hconn⟩
      have hC₂_ham : G_M.IsHamiltonCycle C₂ := by
        refine ⟨?_, fun v => by rw [G.deg_completeSide_internal (m := 4) p M hlf Sᶜ v]; exact hSc.2 v⟩
        have : Nonempty V := hSc.1.nonempty
        refine SimpleGraph.Connected.mk fun u v => ?_
        rcases hSc.1 u v with ⟨w⟩
        induction w with
        | nil => exact .refl _
        | @cons x y z hxy _ ih =>
          obtain ⟨e, heSc, heend⟩ := (G.adj_toSimpleGraph_iff Sᶜ x y).mp hxy
          have hstep : (G_M.toSimpleGraph C₂).Adj x y :=
            ⟨Sum.inl e, mem_map.mpr ⟨e, heSc, rfl⟩, heend⟩
          exact hstep.reachable.trans ih
      have hdisj : Disjoint C₁ C₂ := by
        rw [Finset.disjoint_left]
        intro g h1 h2
        rcases mem_map.mp h2 with ⟨e, heSc, rfl⟩
        rcases mem_union.mp h1 with h_in | h_art
        · rcases mem_map.mp h_in with ⟨e', he'S, hEq⟩
          exact (mem_compl.mp heSc) ((Sum.inl.inj (show Sum.inl e' = Sum.inl e from hEq)) ▸ he'S)
        · rcases mem_map.mp h_art with ⟨a, _, hEq⟩
          change Sum.inr a = Sum.inl e at hEq; exact nomatch hEq
      have hunion : C₁ ∪ C₂ = univ := by
        ext g
        simp only [mem_union, mem_univ, iff_true, C₁, C₂, S_art, mem_map, Function.Embedding.coeFn_mk]
        rcases g with e | a
        · by_cases he : e ∈ S
          · exact Or.inl (Or.inl ⟨e, he, rfl⟩)
          · exact Or.inr ⟨e, mem_compl.mpr he, rfl⟩
        · exact Or.inl (Or.inr ⟨a, trivial, rfl⟩)
      have hD_mem : s(C₁, C₂) ∈ all4Decomps G p M hlf :=
        mem_filter.mpr ⟨mem_univ _, ⟨hdisj, hunion, hC₁_ham, hC₂_ham⟩, C₁, C₂, rfl, subset_union_right⟩
      refine ⟨s(C₁, C₂), hD_mem, ?_⟩
      have hchoose_eq : Classical.choose (mem_filter.mp hD_mem).2.2 = C₁ := by
        obtain ⟨C₂', hEq, hsubA⟩ := Classical.choose_spec (mem_filter.mp hD_mem).2.2
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1.symm
        · exfalso
          let a₀ : {e : Sym2 (Fin 8) // e ∈ M.pairs} :=
            ⟨s(0, M.mate 0), mem_image_of_mem _ (mem_univ 0)⟩
          have hm : Sum.inr a₀ ∈ C₂ := h2 ▸ hsubA (mem_map.mpr ⟨a₀, mem_univ a₀, rfl⟩)
          rcases mem_map.mp hm with ⟨e, _, hEq'⟩
          change Sum.inl e = Sum.inr a₀ at hEq'; exact nomatch hEq'
      have hS_rec : (univ.filter fun e : E => Sum.inl e ∈ Classical.choose (mem_filter.mp hD_mem).2.2) = S := by
        rw [hchoose_eq]; ext e; simp [C₁, S_art]
      have hfst : ∀ h : ∃ μ' : PerfMatch 8,
          G.IsPathCover (m := 4) p μ'
            (univ.filter fun e : E => Sum.inl e ∈ Classical.choose (mem_filter.mp hD_mem).2.2) ∧
          PerfMatch.MatchConnected μ' M, Classical.choose h = μ := by
        intro h
        have hP' := (Classical.choose_spec h).1
        exact hP'.unique_matching (hS_rec.symm ▸ hP)
      exact Sigma.ext (hfst _) (heq_of_eq hS_rec)
  -- Mod-2 reduction of `∑ μ, (fiber μ).card`!
  have hsum_mod : ∀ (U : Finset (PerfMatch 8)) (f : PerfMatch 8 → ℕ),
      (∑ u ∈ U, f u) % 2 = (U.filter fun u => Odd (f u)).card % 2 := by
    intro U f
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [sum_insert ha, filter_insert]
      by_cases hodd : Odd (f a)
      · simp only [hodd, ↓reduceIte, card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1)]
        rcases hodd with ⟨k, hk⟩; omega
      · simp only [hodd, ↓reduceIte]
        have hev : f a % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (f a) with h0 | h1
          · exact h0
          · exact absurd (Nat.odd_iff.mpr h1) hodd
        omega
  have hfilt : ((univ.filter fun μ : PerfMatch 8 => PerfMatch.MatchConnected μ M).filter
      fun μ => Odd (fiber μ).card) =
      (univ.filter fun μ : PerfMatch 8 => PerfMatch.MatchConnected μ M ∧ sideParity8 G p μ = true) := by
    ext μ; simp [sideParity8, fiber]
  rw [hcard_eq, Nat.odd_iff, hsum_mod, hfilt, ← Nat.odd_iff]
  unfold closureParity8
  exact (decide_eq_true_iff).symm

/-- Helper: XOR of 4 Booleans equals `decide (Odd (a + b + c + d))`. -/
private lemma xor4_eq_decide_odd (a b c d : ℕ) :
    xor (decide (Odd a)) (xor (decide (Odd b)) (xor (decide (Odd c)) (decide (Odd d)))) =
      decide (Odd (a + b + c + d)) := by
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb := Nat.mod_two_eq_zero_or_one b
  have hc := Nat.mod_two_eq_zero_or_one c
  have hd := Nat.mod_two_eq_zero_or_one d
  have hiff : ∀ n : ℕ, decide (Odd n) = (n % 2 == 1) := fun n => by
    by_cases h : Odd n
    · simp [h, Nat.odd_iff.mp h]
    · have h0 : n % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · exact h0
        · exact absurd (Nat.odd_iff.mpr h1) h
      simp [h, h0]
  rw [hiff a, hiff b, hiff c, hiff d, hiff (a + b + c + d)]
  have hmod : (a + b + c + d) % 2 = (a % 2 + b % 2 + c % 2 + d % 2) % 2 := by omega
  rw [hmod]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    rcases hd with hd | hd <;> rw [ha, hb, hc, hd] <;> decide

omit [Fintype V] in
/-- Symmetry of `twoTwoSplitDecomps` under swapping the two artificial edges `e₁, e₂`. -/
lemma twoTwoSplitDecomps_comm (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) (hlf : Multigraph.IsLoopFree p M)
    (e₁ e₂ : {e : Sym2 (Fin 8) // e ∈ M.pairs}) :
    twoTwoSplitDecomps G p M hlf e₁ e₂ = twoTwoSplitDecomps G p M hlf e₂ e₁ := by
  ext D; unfold twoTwoSplitDecomps; simp only [mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨hH, C₁, C₂, hEq, h1, h2, hall⟩ <;>
    exact ⟨hH, C₁, C₂, hEq, h2, h1, fun a ha1 ha2 => hall a ha2 ha1⟩

omit [Fintype V] in
/-- Complement symmetry of `twoTwoSplitDecomps`: if `M.pairs = {e₁, e₂, e₃, e₄}` (4 distinct
pairs), then `twoTwoSplitDecomps e₁ e₂ = twoTwoSplitDecomps e₃ e₄`. -/
lemma twoTwoSplitDecomps_compl (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) (hlf : Multigraph.IsLoopFree p M)
    {e₁ e₂ e₃ e₄ : {e : Sym2 (Fin 8) // e ∈ M.pairs}}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) :
    twoTwoSplitDecomps G p M hlf e₁ e₂ = twoTwoSplitDecomps G p M hlf e₃ e₄ := by
  have huniv : (univ : Finset {e : Sym2 (Fin 8) // e ∈ M.pairs}) = {e₁, e₂, e₃, e₄} := by
    symm
    refine Finset.eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_univ, Fintype.card_coe, M.card_pairs (m := 4)]
    rw [card_insert_of_notMem (by simp [h12, h13, h14]),
        card_insert_of_notMem (by simp [h23, h24]),
        card_pair h34]
  have hdir : ∀ {a₁ a₂ b₁ b₂ : {e : Sym2 (Fin 8) // e ∈ M.pairs}},
      (univ : Finset {e : Sym2 (Fin 8) // e ∈ M.pairs}) = {a₁, a₂, b₁, b₂} →
      b₁ ≠ a₁ → b₁ ≠ a₂ → b₂ ≠ a₁ → b₂ ≠ a₂ →
      twoTwoSplitDecomps G p M hlf a₁ a₂ ⊆ twoTwoSplitDecomps G p M hlf b₁ b₂ := by
    intro a₁ a₂ b₁ b₂ hu hb11 hb12 hb21 hb22 D hD
    rcases (mem_filter.mp hD).2 with ⟨hH, C₁, C₂, hEq, ha1, ha2, hall⟩
    refine mem_filter.mpr ⟨mem_univ _, hH, C₂, C₁, hEq.trans Sym2.eq_swap,
      hall b₁ hb11 hb12, hall b₂ hb21 hb22, ?_⟩
    intro x hx1 hx2
    have hxm : x ∈ ({a₁, a₂, b₁, b₂} : Finset _) := hu ▸ mem_univ x
    simp only [mem_insert, mem_singleton] at hxm
    rcases hxm with rfl | rfl | rfl | rfl
    · exact ha1
    · exact ha2
    · exact absurd rfl hx1
    · exact absurd rfl hx2
  refine Subset.antisymm (hdir huniv h13.symm h23.symm h14.symm h24.symm) ?_
  have huniv2 : (univ : Finset {e : Sym2 (Fin 8) // e ∈ M.pairs}) = {e₃, e₄, e₁, e₂} := by
    rw [huniv]; ext x; simp; tauto
  exact hdir huniv2 h13 h14 h23 h24

/-- **Thomason 8-Cut Split-Parity Pair Identity**:
For any 4-regular 8-port side multigraph `(G, p)` with `|V| ≥ 3`, any loop-free completion
`M : PerfMatch 8`, and any distinct artificial edges `e₁ ≠ e₂` of `M`:
`A(M) ⊕ s(e₁) ⊕ s(e₂) ⊕ y(e₁, e₂) = false`. -/
theorem eightCut_split_parity_pair (G : Multigraph V E) (hV : 3 ≤ Fintype.card V)
    (p : Fin 8 → V) (hdeg : ∀ v : V, G.deg univ v + Multigraph.portMult p v = 4)
    (M : PerfMatch 8) (hlf : Multigraph.IsLoopFree p M)
    {e₁ e₂ : {e : Sym2 (Fin 8) // e ∈ M.pairs}} (h12 : e₁ ≠ e₂) :
    xor (closureParity8 G p M)
      (xor (decide (Odd (singletonSplitDecomps G p M hlf e₁).card))
        (xor (decide (Odd (singletonSplitDecomps G p M hlf e₂).card))
          (decide (Odd (twoTwoSplitDecomps G p M hlf e₁ e₂).card)))) = false := by
  let G_M := G.completeSide (m := 4) p M hlf
  have hreg_M : G_M.IsFourRegular := G.completeSide_isFourRegular (m := 4) p M hlf hdeg
  -- Extract the complementary two artificial edges `e₃, e₄`!
  have hcard_rest : ((univ : Finset {e : Sym2 (Fin 8) // e ∈ M.pairs}) \ {e₁, e₂}).card = 2 := by
    have h4 : Fintype.card {e : Sym2 (Fin 8) // e ∈ M.pairs} = 4 := by
      rw [Fintype.card_coe]; exact M.card_pairs (m := 4)
    rw [card_sdiff, Finset.inter_univ, card_univ, h4, card_pair h12]
  obtain ⟨e₃, e₄, h34, hpair⟩ := Finset.card_eq_two.mp hcard_rest
  have h3_sdiff : e₃ ∈ (univ : Finset {e : Sym2 (Fin 8) // e ∈ M.pairs}) \ {e₁, e₂} := by rw [hpair]; simp
  have h4_sdiff : e₄ ∈ (univ : Finset {e : Sym2 (Fin 8) // e ∈ M.pairs}) \ {e₁, e₂} := by rw [hpair]; simp
  have h13 : e₁ ≠ e₃ := fun h => (mem_sdiff.mp h3_sdiff).2 (by simp [h])
  have h23 : e₂ ≠ e₃ := fun h => (mem_sdiff.mp h3_sdiff).2 (by simp [h])
  have h14 : e₁ ≠ e₄ := fun h => (mem_sdiff.mp h4_sdiff).2 (by simp [h])
  have h24 : e₂ ≠ e₄ := fun h => (mem_sdiff.mp h4_sdiff).2 (by simp [h])
  have huniv : (univ : Finset {e : Sym2 (Fin 8) // e ∈ M.pairs}) = {e₁, e₂, e₃, e₄} := by
    ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    by_cases hx : x ∈ ({e₁, e₂} : Finset _)
    · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> tauto
    · have hm : x ∈ ({e₃, e₄} : Finset _) := hpair ▸ mem_sdiff.mpr ⟨mem_univ x, hx⟩
      simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> tauto
  -- Apply Thomason Corollary 5.4 (`thomason_even_same`) to `Sum.inr e₃` and `Sum.inr e₄`!
  have h34_sum : (Sum.inr e₃ : Sum E {e : Sym2 (Fin 8) // e ∈ M.pairs}) ≠ Sum.inr e₄ :=
    fun h => h34 (Sum.inr.inj h)
  have heven_same := G_M.thomason_even_same hreg_M hV h34_sum
  let S_same := univ.filter fun D : Sym2 (Finset (Sum E {e : Sym2 (Fin 8) // e ∈ M.pairs})) =>
    G_M.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₃ ∈ C₁ ∧ Sum.inr e₄ ∈ C₁
  let A4 := all4Decomps G p M hlf
  let S1 := singletonSplitDecomps G p M hlf e₁
  let S2 := singletonSplitDecomps G p M hlf e₂
  let Y12 := twoTwoSplitDecomps G p M hlf e₁ e₂
  -- Helper: in any `D = s(C₁, C₂)` with `G_M.IsHamDecomp D`, every edge is in `C₁` xor `C₂`.
  have hdisj_of_elem : ∀ (X Y : Finset (Sym2 (Finset (Sum E {e : Sym2 (Fin 8) // e ∈ M.pairs})))),
      (∀ D ∈ X, ∀ D' ∈ Y, D = D' → False) → Disjoint X Y := fun X Y h =>
    Finset.disjoint_left.mpr fun D h1 h2 => h D h1 D h2 rfl
  have hA4_S1 : Disjoint A4 S1 := hdisj_of_elem _ _ fun D hA _ hB hEq => by
    subst hEq
    rcases (mem_filter.mp hA).2 with ⟨hH, C₁, C₂, rfl, hsub⟩
    rcases (mem_filter.mp hB).2 with ⟨_, A, B, hSym, h1B, hall⟩
    have hord : G_M.IsOrderedHamDecomp C₁ C₂ := hH
    have he1C1 : Sum.inr e₁ ∈ C₁ := hsub (mem_map.mpr ⟨e₁, mem_univ e₁, rfl⟩)
    have he3C1 : Sum.inr e₃ ∈ C₁ := hsub (mem_map.mpr ⟨e₃, mem_univ e₃, rfl⟩)
    rcases Sym2.eq_iff.mp hSym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hord.1 he1C1 h1B
    · exact Finset.disjoint_left.mp hord.1 he3C1 (hall e₃ h13.symm)
  have hA4_S2 : Disjoint A4 S2 := hdisj_of_elem _ _ fun D hA _ hB hEq => by
    subst hEq
    rcases (mem_filter.mp hA).2 with ⟨hH, C₁, C₂, rfl, hsub⟩
    rcases (mem_filter.mp hB).2 with ⟨_, A, B, hSym, h2B, hall⟩
    have hord : G_M.IsOrderedHamDecomp C₁ C₂ := hH
    have he2C1 : Sum.inr e₂ ∈ C₁ := hsub (mem_map.mpr ⟨e₂, mem_univ e₂, rfl⟩)
    have he3C1 : Sum.inr e₃ ∈ C₁ := hsub (mem_map.mpr ⟨e₃, mem_univ e₃, rfl⟩)
    rcases Sym2.eq_iff.mp hSym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hord.1 he2C1 h2B
    · exact Finset.disjoint_left.mp hord.1 he3C1 (hall e₃ h23.symm)
  have hA4_Y12 : Disjoint A4 Y12 := hdisj_of_elem _ _ fun D hA _ hB hEq => by
    subst hEq
    rcases (mem_filter.mp hA).2 with ⟨hH, C₁, C₂, rfl, hsub⟩
    rcases (mem_filter.mp hB).2 with ⟨_, A, B, hSym, h1A, _, hall⟩
    have hord : G_M.IsOrderedHamDecomp C₁ C₂ := hH
    have he1C1 : Sum.inr e₁ ∈ C₁ := hsub (mem_map.mpr ⟨e₁, mem_univ e₁, rfl⟩)
    have he3C1 : Sum.inr e₃ ∈ C₁ := hsub (mem_map.mpr ⟨e₃, mem_univ e₃, rfl⟩)
    rcases Sym2.eq_iff.mp hSym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hord.1 he3C1 (hall e₃ h13.symm h23.symm)
    · exact Finset.disjoint_left.mp hord.1 he1C1 h1A
  have hS1_S2 : Disjoint S1 S2 := hdisj_of_elem _ _ fun D hA _ hB hEq => by
    subst hEq
    rcases (mem_filter.mp hA).2 with ⟨hH, C₁, C₂, rfl, h1C2, hall1⟩
    rcases (mem_filter.mp hB).2 with ⟨_, A, B, hSym, h2B, hall2⟩
    have hord : G_M.IsOrderedHamDecomp C₁ C₂ := hH
    rcases Sym2.eq_iff.mp hSym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hord.1 (hall1 e₂ h12.symm) h2B
    · exact Finset.disjoint_left.mp hord.1 (hall1 e₃ h13.symm) (hall2 e₃ h23.symm)
  have hS1_Y12 : Disjoint S1 Y12 := hdisj_of_elem _ _ fun D hA _ hB hEq => by
    subst hEq
    rcases (mem_filter.mp hA).2 with ⟨hH, C₁, C₂, rfl, h1C2, hall1⟩
    rcases (mem_filter.mp hB).2 with ⟨_, A, B, hSym, h1A, h2A, hallY⟩
    have hord : G_M.IsOrderedHamDecomp C₁ C₂ := hH
    rcases Sym2.eq_iff.mp hSym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hord.1 h1A h1C2
    · exact Finset.disjoint_left.mp hord.1 (hall1 e₂ h12.symm) h2A
  have hS2_Y12 : Disjoint S2 Y12 := hdisj_of_elem _ _ fun D hA _ hB hEq => by
    subst hEq
    rcases (mem_filter.mp hA).2 with ⟨hH, C₁, C₂, rfl, h2C2, hall2⟩
    rcases (mem_filter.mp hB).2 with ⟨_, A, B, hSym, h1A, h2A, hallY⟩
    have hord : G_M.IsOrderedHamDecomp C₁ C₂ := hH
    rcases Sym2.eq_iff.mp hSym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hord.1 h2A h2C2
    · exact Finset.disjoint_left.mp hord.1 (hall2 e₁ h12) h1A
  have hunion_same : S_same = A4 ∪ (S1 ∪ (S2 ∪ Y12)) := by
    ext D
    simp only [S_same, A4, S1, S2, Y12, all4Decomps, singletonSplitDecomps, twoTwoSplitDecomps,
      mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hH, C₁, C₂, rfl, h3C1, h4C1⟩
      have hord : G_M.IsOrderedHamDecomp C₁ C₂ := hH
      have h1u : Sum.inr e₁ ∈ C₁ ∪ C₂ := by rw [hord.2.1]; exact mem_univ _
      have h2u : Sum.inr e₂ ∈ C₁ ∪ C₂ := by rw [hord.2.1]; exact mem_univ _
      rcases mem_union.mp h1u with h1C1 | h1C2 <;> rcases mem_union.mp h2u with h2C1 | h2C2
      · left; refine ⟨hH, C₁, C₂, rfl, ?_⟩
        intro g hg; rcases mem_map.mp hg with ⟨a, _, rfl⟩
        have ha : a ∈ ({e₁, e₂, e₃, e₄} : Finset _) := huniv ▸ mem_univ a
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> assumption
      · right; right; left; refine ⟨hH, C₁, C₂, rfl, h2C2, fun a ha => ?_⟩
        have hm : a ∈ ({e₁, e₂, e₃, e₄} : Finset _) := huniv ▸ mem_univ a
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact h1C1
        · exact absurd rfl ha
        · exact h3C1
        · exact h4C1
      · right; left; refine ⟨hH, C₁, C₂, rfl, h1C2, fun a ha => ?_⟩
        have hm : a ∈ ({e₁, e₂, e₃, e₄} : Finset _) := huniv ▸ mem_univ a
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd rfl ha
        · exact h2C1
        · exact h3C1
        · exact h4C1
      · right; right; right; refine ⟨hH, C₂, C₁, Sym2.eq_swap, h1C2, h2C2, fun a ha1 ha2 => ?_⟩
        have hm : a ∈ ({e₁, e₂, e₃, e₄} : Finset _) := huniv ▸ mem_univ a
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd rfl ha1
        · exact absurd rfl ha2
        · exact h3C1
        · exact h4C1
    · rintro (⟨hH, C₁, C₂, rfl, hsub⟩ | ⟨hH, C₁, C₂, rfl, _, hall⟩ |
        ⟨hH, C₁, C₂, rfl, _, hall⟩ | ⟨hH, C₁, C₂, rfl, _, _, hall⟩)
      · exact ⟨hH, C₁, C₂, rfl, hsub (mem_map.mpr ⟨e₃, mem_univ e₃, rfl⟩),
          hsub (mem_map.mpr ⟨e₄, mem_univ e₄, rfl⟩)⟩
      · exact ⟨hH, C₁, C₂, rfl, hall e₃ h13.symm, hall e₄ h14.symm⟩
      · exact ⟨hH, C₁, C₂, rfl, hall e₃ h23.symm, hall e₄ h24.symm⟩
      · exact ⟨hH, C₂, C₁, Sym2.eq_swap, hall e₃ h13.symm h23.symm, hall e₄ h14.symm h24.symm⟩
  have hcard_same : S_same.card = A4.card + S1.card + S2.card + Y12.card := by
    rw [hunion_same,
        card_union_of_disjoint (Finset.disjoint_union_right.mpr
          ⟨hA4_S1, Finset.disjoint_union_right.mpr ⟨hA4_S2, hA4_Y12⟩⟩),
        card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hS1_S2, hS1_Y12⟩),
        card_union_of_disjoint hS2_Y12]
    omega
  have huniv_filter_eq :
      ∀ (f₁ f₂ : Fintype (Sym2 (Finset (Sum E {e : Sym2 (Fin 8) // e ∈ M.pairs}))))
        {q : Sym2 (Finset (Sum E {e : Sym2 (Fin 8) // e ∈ M.pairs})) → Prop}
        (d₁ d₂ : DecidablePred q),
      @Finset.filter _ q d₁ (@Finset.univ _ f₁) = @Finset.filter _ q d₂ (@Finset.univ _ f₂) := by
    intro f₁ f₂ q d₁ d₂; ext a; simp [@Finset.mem_filter, @Finset.mem_univ]
  have hevS : Even S_same.card := by
    rcases heven_same with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [← hm]; dsimp only [S_same]
    exact congrArg Finset.card (huniv_filter_eq _ _ _ _)
  have hA4_eq : closureParity8 G p M = decide (Odd A4.card) := by
    by_cases h : Odd A4.card
    · rw [(all4Decomps_odd_iff_closureParity8 G p M hlf).mp h, decide_eq_true h]
    · have hf : closureParity8 G p M = false := by
        cases hc : closureParity8 G p M
        · rfl
        · exact absurd ((all4Decomps_odd_iff_closureParity8 G p M hlf).mpr hc) h
      rw [hf, decide_eq_false h]
  rw [hA4_eq, xor4_eq_decide_odd, ← hcard_same, decide_eq_false_iff_not]
  exact Nat.not_odd_iff_even.mpr hevS

/-- **Thomason 8-Cut Singleton-Sum Identity**:
For pairwise distinct artificial edges `e₁, e₂, e₃, e₄` of a loop-free completion `M : PerfMatch 8`,
`s(e₁) ⊕ s(e₂) ⊕ s(e₃) ⊕ s(e₄) = false`. -/
theorem eightCut_split_parity_sum_s (G : Multigraph V E) (hV : 3 ≤ Fintype.card V)
    (p : Fin 8 → V) (hdeg : ∀ v : V, G.deg univ v + Multigraph.portMult p v = 4)
    (M : PerfMatch 8) (hlf : Multigraph.IsLoopFree p M)
    {e₁ e₂ e₃ e₄ : {e : Sym2 (Fin 8) // e ∈ M.pairs}}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) :
    xor (decide (Odd (singletonSplitDecomps G p M hlf e₁).card))
      (xor (decide (Odd (singletonSplitDecomps G p M hlf e₂).card))
        (xor (decide (Odd (singletonSplitDecomps G p M hlf e₃).card))
          (decide (Odd (singletonSplitDecomps G p M hlf e₄).card)))) = false := by
  have hA12 := eightCut_split_parity_pair G hV p hdeg M hlf h12
  have hA34 := eightCut_split_parity_pair G hV p hdeg M hlf h34
  rw [twoTwoSplitDecomps_compl G p M hlf h12 h13 h14 h23 h24 h34] at hA12
  generalize closureParity8 G p M = a at hA12 hA34
  generalize decide (Odd (singletonSplitDecomps G p M hlf e₁).card) = s1 at hA12 ⊢
  generalize decide (Odd (singletonSplitDecomps G p M hlf e₂).card) = s2 at hA12 ⊢
  generalize decide (Odd (singletonSplitDecomps G p M hlf e₃).card) = s3 at hA34 ⊢
  generalize decide (Odd (singletonSplitDecomps G p M hlf e₄).card) = s4 at hA34 ⊢
  generalize decide (Odd (twoTwoSplitDecomps G p M hlf e₃ e₄).card) = y at hA12 hA34
  cases a <;> cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases y <;> simp_all

/-- Canonical 2-port matching pairing `0` and `1`. -/
def perfMatch2 : PerfMatch 2 where
  mate := fun k => if k.1 = 0 then 1 else 0
  invol := by decide
  ne_self := by decide

/-- **Literal singleton support** on `(G, p)` for a pair `a ≠ b : Fin 8`: there exists a spanning
1-path cover `S` between `p a` and `p b` whose unused edges `Sᶜ` form a spanning 3-path cover on
the remaining 6 port labels (coincident ports natively supported as singleton paths). -/
def HasSingletonSupport (G : Multigraph V E) (p : Fin 8 → V) (a b : Fin 8) : Prop :=
  a ≠ b ∧ ∃ (S : Finset E) (ι₂ : Fin 2 ↪ Fin 8) (ι₆ : Fin 6 ↪ Fin 8) (μ₆ : PerfMatch 6),
    ι₂ 0 = a ∧ ι₂ 1 = b ∧
    (∀ i : Fin 2, ∀ j : Fin 6, ι₂ i ≠ ι₆ j) ∧
    G.IsPathCover (m := 1) (p ∘ ι₂) perfMatch2 S ∧
    G.IsPathCover (m := 3) (p ∘ ι₆) μ₆ Sᶜ

omit [Fintype V] in
/-- `HasSingletonSupport` is symmetric in `(a, b)`. -/
lemma HasSingletonSupport.symm {G : Multigraph V E} {p : Fin 8 → V} {a b : Fin 8}
    (h : HasSingletonSupport G p a b) : HasSingletonSupport G p b a := by
  rcases h with ⟨hab, S, ι₂, ι₆, μ₆, h0, h1, hdisj, hP1, hP3⟩
  let sw : Fin 2 ≃ Fin 2 := ⟨perfMatch2.mate, perfMatch2.mate, perfMatch2.invol, perfMatch2.invol⟩
  refine ⟨hab.symm, S, sw.toEmbedding.trans ι₂, ι₆, μ₆, by simpa [sw, perfMatch2] using h1,
    by simpa [sw, perfMatch2] using h0, fun i j => hdisj (sw i) j, ?_, hP3⟩
  refine ⟨fun v => ?_, fun i => ?_, fun v => ?_⟩
  · have hpm : Multigraph.portMult (p ∘ (sw.toEmbedding.trans ι₂)) v = Multigraph.portMult (p ∘ ι₂) v := by
      unfold Multigraph.portMult
      refine Finset.card_bij (fun k _ => sw k) ?_ ?_ ?_
      · intro k hk; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
      · intro x _ y _ hEq; exact sw.injective hEq
      · intro k hk; exact ⟨sw.symm k, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hk).2⟩, by simp⟩
    rw [hpm]; exact hP1.1 v
  · have h2 := hP1.2.1 (sw i)
    have hsw : perfMatch2.mate (sw i) = sw (perfMatch2.mate i) := rfl
    simpa [Function.comp, sw, hsw] using h2
  · obtain ⟨i, hi⟩ := hP1.2.2 v
    exact ⟨sw.symm i, by simpa [Function.comp, sw, perfMatch2.invol] using hi⟩

/-- **Literal 2-path cover support** on `(G, p)` for a 4-label block `ι : Fin 4 ↪ Fin 8` and
matching `μ : PerfMatch 4`. -/
def HasTwoCoverSupport (G : Multigraph V E) (p : Fin 8 → V)
    (ι : Fin 4 ↪ Fin 8) (μ : PerfMatch 4) : Prop :=
  ∃ S : Finset E, G.IsPathCover (m := 2) (p ∘ ι) μ S

/-- **Literal 1-path + 3-path extraction**: if `singletonSplitDecomps G p M hlf e` is nonempty
(in particular, whenever its parity is odd) and `e.1 = s(a, b)`, then `HasSingletonSupport G p a b`. -/
theorem singletonSplit_nonempty_implies_support (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) (hlf : Multigraph.IsLoopFree p M)
    (e : {e : Sym2 (Fin 8) // e ∈ M.pairs}) (hne : (singletonSplitDecomps G p M hlf e).Nonempty)
    {a b : Fin 8} (he : e.1 = s(a, b)) :
    HasSingletonSupport G p a b := by
  have hmab : M.mate a = b := (PerfMatch.mem_pairs_iff M a b).mp (he ▸ e.2)
  have hab : a ≠ b := hmab ▸ (M.ne_self a).symm
  obtain ⟨D, hD⟩ := hne
  rcases (mem_filter.mp hD).2 with ⟨hH, C₁, C₂, rfl, heC2, hallC1⟩
  let G_M := G.completeSide (m := 4) p M hlf
  have hord : G_M.IsOrderedHamDecomp C₁ C₂ := hH
  let S₂ : Finset E := univ.filter fun x => Sum.inl x ∈ C₂
  have hS1_eq : (univ.filter fun x : E => Sum.inl x ∈ C₁) = S₂ᶜ := by
    ext x
    simp only [S₂, mem_compl, mem_filter, mem_univ, true_and]
    exact ⟨fun h1 h2 => Finset.disjoint_left.mp hord.1 h1 h2,
           fun hnot => (mem_union.mp (hord.2.1.symm ▸ mem_univ (Sum.inl x))).resolve_right hnot⟩
  -- Embedding `ι₂ : Fin 2 ↪ Fin 8` for `{a, b}`:
  let ι₂ : Fin 2 ↪ Fin 8 :=
    ⟨fun k => if k.1 = 0 then a else b, by
      intro x y h
      by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
      · exact Fin.ext (hx.trans hy.symm)
      · simp only [hx, hy, ↓reduceIte] at h; exact absurd h hab
      · simp only [hx, hy, ↓reduceIte] at h; exact absurd h.symm hab
      · exact Fin.ext (by omega)⟩
  have hι₂_match : ∀ k : Fin 2, M.mate (ι₂ k) = ι₂ (perfMatch2.mate k) := by
    intro ⟨k, hk⟩
    by_cases h0 : k = 0
    · subst h0; simp [ι₂, perfMatch2, hmab]
    · have h1 : k = 1 := by omega
      subst h1; simp [ι₂, perfMatch2, ← hmab, M.invol]
  have hC₂_eq : C₂ = S₂.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      ((univ : Finset (Fin 2)).image fun k =>
        ⟨s(ι₂ k, M.mate (ι₂ k)), mem_image_of_mem _ (mem_univ _)⟩).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    have himg : ((univ : Finset (Fin 2)).image fun k =>
        (⟨s(ι₂ k, M.mate (ι₂ k)), mem_image_of_mem _ (mem_univ _)⟩ : {e : Sym2 (Fin 8) // e ∈ M.pairs})) =
        {e} := by
      ext x; simp only [mem_image, mem_univ, true_and, mem_singleton, Subtype.ext_iff]
      constructor
      · rintro ⟨⟨k, hk⟩, hkx⟩
        rw [← hkx]
        by_cases h0 : k = 0
        · subst h0; simp [ι₂, hmab, he]
        · have h1 : k = 1 := by omega
          subst h1; simp [ι₂, ← hmab, M.invol, Sym2.eq_swap, he]
      · intro hx; exact ⟨0, by simp [ι₂, hmab, ← he, hx]⟩
    rw [himg]
    ext g; rcases g with x | y
    · simp [S₂]
    · simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, mem_singleton, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_left, Sum.inr.injEq]
      by_cases hy : y = e
      · subst hy; simp [heC2]
      · have hnot : Sum.inr y ∉ C₂ := fun hm => Finset.disjoint_left.mp hord.1 (hallC1 y hy) hm
        simp [Ne.symm hy, hnot]
  obtain ⟨μ₂, hP₂, _⟩ :=
    (G.completeSide_subset_isPathCover (m := 4) (r := 1) (by omega) p M hlf ι₂ perfMatch2 hι₂_match S₂).mp
      (hC₂_eq ▸ hord.2.2.2)
  have hμ₂_eq : μ₂ = perfMatch2 := by
    apply PerfMatch.ext; funext ⟨k, hk⟩
    have hne : (μ₂.mate ⟨k, hk⟩).1 ≠ k := fun h => μ₂.ne_self ⟨k, hk⟩ (Fin.ext h)
    have hlt := (μ₂.mate ⟨k, hk⟩).2
    by_cases h0 : k = 0
    · subst h0; apply Fin.ext; change (μ₂.mate ⟨0, hk⟩).1 = 1; omega
    · have h1 : k = 1 := by omega
      subst h1; apply Fin.ext; change (μ₂.mate ⟨1, hk⟩).1 = 0; omega
  rw [hμ₂_eq] at hP₂
  -- Now extract the complementary 6-port embedding `ι₆ : Fin 6 ↪ Fin 8` and 3-path cover on `S₂ᶜ`!
  let rest : Finset (Fin 8) := univ \ {a, b}
  have hrest_card : Fintype.card {x : Fin 8 // x ∈ rest} = 6 := by
    rw [Fintype.card_coe]; dsimp only [rest]
    rw [card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin, card_pair hab]
  let e6 : Fin 6 ≃ {x : Fin 8 // x ∈ rest} := (Fintype.equivFinOfCardEq hrest_card).symm
  let ι₆ : Fin 6 ↪ Fin 8 := ⟨fun j => (e6 j).1, fun x y h => e6.injective (Subtype.ext h)⟩
  have hι₆_apply : ∀ j : Fin 6, ι₆ j = (e6 j).1 := fun _ => rfl
  have hM_rest : ∀ x : Fin 8, x ∈ rest → M.mate x ∈ rest := by
    intro x hx
    simp only [rest, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hx ⊢
    refine ⟨fun h => hx.2 (by rw [← hmab, ← h, M.invol]),
            fun h => hx.1 (by rw [← hmab] at h; have := congrArg M.mate h; rw [M.invol, M.invol] at this; exact this)⟩
  let M₆ : PerfMatch 6 :=
    { mate := fun j => e6.symm ⟨M.mate (e6 j).1, hM_rest _ (e6 j).2⟩
      invol := fun j => by
        apply e6.injective; simp [M.invol]
      ne_self := fun j h => by
        have := congrArg (fun k => (e6 k).1) h
        simp only [Equiv.apply_symm_apply] at this
        exact M.ne_self (e6 j).1 this }
  have hι₆_match : ∀ j : Fin 6, M.mate (ι₆ j) = ι₆ (M₆.mate j) := fun j => by
    rw [hι₆_apply, hι₆_apply]; change M.mate (e6 j).1 = (e6 (e6.symm ⟨M.mate (e6 j).1, _⟩)).1
    rw [Equiv.apply_symm_apply]
  have hC₁_eq : C₁ = S₂ᶜ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      ((univ : Finset (Fin 6)).image fun j =>
        ⟨s(ι₆ j, M.mate (ι₆ j)), mem_image_of_mem _ (mem_univ _)⟩).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    have himg : ((univ : Finset (Fin 6)).image fun j =>
        (⟨s(ι₆ j, M.mate (ι₆ j)), mem_image_of_mem _ (mem_univ _)⟩ : {e : Sym2 (Fin 8) // e ∈ M.pairs})) =
        univ.erase e := by
      ext y; simp only [mem_image, mem_univ, true_and, mem_erase, and_true, Subtype.ext_iff]
      constructor
      · rintro ⟨j, hjy⟩ hEq
        have hj_rest : (e6 j).1 ∈ rest := (e6 j).2
        have hmem : (e6 j).1 ∈ s(a, b) := by
          have : (e6 j).1 ∈ s(ι₆ j, M.mate (ι₆ j)) := by rw [hι₆_apply]; exact Sym2.mem_mk_left _ _
          rw [hjy, hEq, he] at this; exact this
        rw [Sym2.mem_iff] at hmem
        exact (mem_sdiff.mp hj_rest).2 (by simp [hmem])
      · intro hne_e
        rcases mem_image.mp y.2 with ⟨k, _, hk⟩
        have hk_rest : k ∈ rest := by
          simp only [rest, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
          refine ⟨fun h => hne_e (Subtype.ext (by rw [← hk, h, hmab, he])),
                  fun h => hne_e (Subtype.ext (by rw [← hk, h, ← hmab, M.invol, Sym2.eq_swap, hmab, he]))⟩
        refine ⟨e6.symm ⟨k, hk_rest⟩, ?_⟩
        rw [hι₆_apply, Equiv.apply_symm_apply]; exact hk
    rw [himg]
    ext g; rcases g with x | y
    · simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, or_false, Sum.inl.injEq, exists_eq_right]
      rw [← hS1_eq]; simp
    · simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, false_or, mem_erase, mem_univ, and_true, Sum.inr.injEq, exists_eq_right]
      by_cases hy : y = e
      · subst hy
        have hnot : Sum.inr y ∉ C₁ := fun hm => Finset.disjoint_left.mp hord.1 hm heC2
        simp [hnot]
      · simp [hy, hallC1 y hy]
  obtain ⟨μ₆, hP₆, _⟩ :=
    (G.completeSide_subset_isPathCover (m := 4) (r := 3) (by omega) p M hlf ι₆ M₆ hι₆_match S₂ᶜ).mp
      (hC₁_eq ▸ hord.2.2.1)
  refine ⟨hab, S₂, ι₂, ι₆, μ₆, rfl, rfl, ?_, hP₂, hP₆⟩
  intro i j hEq
  have hj_rest : ι₆ j ∈ rest := (e6 j).2
  have hi_ab : ι₂ i ∈ ({a, b} : Finset (Fin 8)) := by
    fin_cases i <;> simp [ι₂]
  exact (mem_sdiff.mp hj_rest).2 (hEq ▸ hi_ab)

/-- **Literal 2-path cover extraction**: if `twoTwoSplitDecomps G p M hlf e₁ e₂` is nonempty and
`ι : Fin 4 ↪ Fin 8` is a 4-label block carrying `{e₁, e₂}` with induced artificial matching
`M_L : PerfMatch 4`, then there exists `μ ≠ M_L` with `HasTwoCoverSupport G p ι μ`. -/
theorem twoTwoSplit_nonempty_implies_twoCover (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) (hlf : Multigraph.IsLoopFree p M)
    {e₁ e₂ : {e : Sym2 (Fin 8) // e ∈ M.pairs}} (h12 : e₁ ≠ e₂)
    (hne : (twoTwoSplitDecomps G p M hlf e₁ e₂).Nonempty)
    (ι : Fin 4 ↪ Fin 8) (M_L : PerfMatch 4)
    (hι_match : ∀ k : Fin 4, M.mate (ι k) = ι (M_L.mate k))
    (hι_pairs : M_L.pairs.image (Sym2.map ι) = {e₁.1, e₂.1}) :
    ∃ μ : PerfMatch 4, μ ≠ M_L ∧ HasTwoCoverSupport G p ι μ := by
  obtain ⟨D, hD⟩ := hne
  rcases (mem_filter.mp hD).2 with ⟨hH, C₁, C₂, rfl, h1C1, h2C1, hallC2⟩
  let G_M := G.completeSide (m := 4) p M hlf
  have hord : G_M.IsOrderedHamDecomp C₁ C₂ := hH
  let S₁ : Finset E := univ.filter fun x => Sum.inl x ∈ C₁
  have himg : ((univ : Finset (Fin 4)).image fun k =>
      (⟨s(ι k, M.mate (ι k)), mem_image_of_mem _ (mem_univ _)⟩ : {e : Sym2 (Fin 8) // e ∈ M.pairs})) =
      {e₁, e₂} := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton, Subtype.ext_iff]
    constructor
    · rintro ⟨k, hkx⟩
      rw [← hkx]
      have hm : s(ι k, M.mate (ι k)) ∈ M_L.pairs.image (Sym2.map ι) := by
        rw [hι_match k]
        exact mem_image.mpr ⟨s(k, M_L.mate k), mem_image_of_mem _ (mem_univ k), rfl⟩
      rw [hι_pairs, mem_insert, mem_singleton] at hm
      exact hm
    · intro hx
      have hm : x.1 ∈ M_L.pairs.image (Sym2.map ι) := by
        rw [hι_pairs, mem_insert, mem_singleton]; exact hx
      rcases mem_image.mp hm with ⟨eL, heL, hmap⟩
      rcases mem_image.mp heL with ⟨k, _, rfl⟩
      refine ⟨k, ?_⟩
      change s(ι k, M.mate (ι k)) = x.1
      rw [hι_match k]; exact hmap
  have hC₁_eq : C₁ = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      ((univ : Finset (Fin 4)).image fun k =>
        ⟨s(ι k, M.mate (ι k)), mem_image_of_mem _ (mem_univ _)⟩).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    rw [himg]
    ext g; rcases g with x | y
    · simp [S₁]
    · simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, mem_insert, mem_singleton,
        reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right]
      by_cases hy1 : y = e₁
      · subst hy1; simp [h1C1]
      · by_cases hy2 : y = e₂
        · subst hy2; simp [h2C1]
        · have hnot : Sum.inr y ∉ C₁ := fun hm => Finset.disjoint_left.mp hord.1 hm (hallC2 y hy1 hy2)
          simp [hy1, hy2, hnot]
  obtain ⟨μ, hP, hconn⟩ :=
    (G.completeSide_subset_isPathCover (m := 4) (r := 2) (by omega) p M hlf ι M_L hι_match S₁).mp
      (hC₁_eq ▸ hord.2.2.1)
  have hneM : μ ≠ M_L := (PerfMatch.matchConnected_fin4_iff μ M_L).mp hconn
  exact ⟨μ, hneM, S₁, hP⟩

/-- Uniform extended singleton split parity `s(M, e) ∈ Bool`: equals `decide (Odd |singletonSplit|)`
when `M` is loop-free and `e ∈ M.pairs`, and `false` otherwise (matching `sheehan-eight-support.md`
§1: non-loop-free completions have `A = 0` and all split parities set to `0`). -/
noncomputable def extSingletonParity (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) (e : Sym2 (Fin 8)) : Bool :=
  if h : Multigraph.IsLoopFree p M ∧ e ∈ M.pairs then
    decide (Odd (singletonSplitDecomps G p M h.1 ⟨e, h.2⟩).card)
  else false

/-- Uniform extended 2+2 split parity `y(M, e₁, e₂) ∈ Bool`. -/
noncomputable def extTwoTwoParity (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) (e₁ e₂ : Sym2 (Fin 8)) : Bool :=
  if h : Multigraph.IsLoopFree p M ∧ e₁ ∈ M.pairs ∧ e₂ ∈ M.pairs ∧ e₁ ≠ e₂ then
    decide (Odd (twoTwoSplitDecomps G p M h.1 ⟨e₁, h.2.1⟩ ⟨e₂, h.2.2.1⟩).card)
  else false

lemma extSplit_pair_law (G : Multigraph V E) (hV : 3 ≤ Fintype.card V)
    (p : Fin 8 → V) (hdeg : ∀ v : V, G.deg univ v + Multigraph.portMult p v = 4)
    (M : PerfMatch 8) {e₁ e₂ : Sym2 (Fin 8)}
    (h1 : e₁ ∈ M.pairs) (h2 : e₂ ∈ M.pairs) (h12 : e₁ ≠ e₂) :
    xor (closureParity8 G p M)
      (xor (extSingletonParity G p M e₁)
        (xor (extSingletonParity G p M e₂) (extTwoTwoParity G p M e₁ e₂))) = false := by
  by_cases hlf : Multigraph.IsLoopFree p M
  · unfold extSingletonParity extTwoTwoParity
    simp only [hlf, h1, h2, h12, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    exact eightCut_split_parity_pair G hV p hdeg M hlf (show (⟨e₁, h1⟩ : {e // e ∈ M.pairs}) ≠ ⟨e₂, h2⟩ from
      fun h => h12 (congrArg Subtype.val h))
  · rw [closureParity8_of_not_loopFree G p M hlf]
    unfold extSingletonParity extTwoTwoParity
    have hna : ¬ (Multigraph.IsLoopFree p M ∧ e₁ ∈ M.pairs) := fun h => hlf h.1
    have hnb : ¬ (Multigraph.IsLoopFree p M ∧ e₂ ∈ M.pairs) := fun h => hlf h.1
    have hnc : ¬ (Multigraph.IsLoopFree p M ∧ e₁ ∈ M.pairs ∧ e₂ ∈ M.pairs ∧ e₁ ≠ e₂) := fun h => hlf h.1
    simp only [hna, hnb, hnc, ↓reduceDIte]; rfl

lemma extSplit_sum_s_law (G : Multigraph V E) (hV : 3 ≤ Fintype.card V)
    (p : Fin 8 → V) (hdeg : ∀ v : V, G.deg univ v + Multigraph.portMult p v = 4)
    (M : PerfMatch 8) {e₁ e₂ e₃ e₄ : Sym2 (Fin 8)}
    (h1 : e₁ ∈ M.pairs) (h2 : e₂ ∈ M.pairs) (h3 : e₃ ∈ M.pairs) (h4 : e₄ ∈ M.pairs)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) :
    xor (extSingletonParity G p M e₁)
      (xor (extSingletonParity G p M e₂)
        (xor (extSingletonParity G p M e₃) (extSingletonParity G p M e₄))) = false := by
  by_cases hlf : Multigraph.IsLoopFree p M
  · unfold extSingletonParity
    simp only [hlf, h1, h2, h3, h4, and_self, ↓reduceDIte]
    exact eightCut_split_parity_sum_s G hV p hdeg M hlf
      (fun h => h12 (congrArg Subtype.val h)) (fun h => h13 (congrArg Subtype.val h))
      (fun h => h14 (congrArg Subtype.val h)) (fun h => h23 (congrArg Subtype.val h))
      (fun h => h24 (congrArg Subtype.val h)) (fun h => h34 (congrArg Subtype.val h))
  · unfold extSingletonParity
    have hna : ¬ (Multigraph.IsLoopFree p M ∧ e₁ ∈ M.pairs) := fun h => hlf h.1
    have hnb : ¬ (Multigraph.IsLoopFree p M ∧ e₂ ∈ M.pairs) := fun h => hlf h.1
    have hnc : ¬ (Multigraph.IsLoopFree p M ∧ e₃ ∈ M.pairs) := fun h => hlf h.1
    have hnd : ¬ (Multigraph.IsLoopFree p M ∧ e₄ ∈ M.pairs) := fun h => hlf h.1
    simp only [hna, hnb, hnc, hnd, ↓reduceDIte]; rfl

omit [Fintype V] in
lemma extTwoTwo_comm (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) (e₁ e₂ : Sym2 (Fin 8)) :
    extTwoTwoParity G p M e₁ e₂ = extTwoTwoParity G p M e₂ e₁ := by
  unfold extTwoTwoParity
  by_cases h : Multigraph.IsLoopFree p M ∧ e₁ ∈ M.pairs ∧ e₂ ∈ M.pairs ∧ e₁ ≠ e₂
  · rcases h with ⟨hlf, h1, h2, h12⟩
    have h21 : e₂ ≠ e₁ := h12.symm
    simp only [hlf, h1, h2, h12, h21, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    rw [twoTwoSplitDecomps_comm]
  · have h' : ¬ (Multigraph.IsLoopFree p M ∧ e₂ ∈ M.pairs ∧ e₁ ∈ M.pairs ∧ e₂ ≠ e₁) :=
      fun ⟨a, b, c, d⟩ => h ⟨a, c, b, d.symm⟩
    simp only [h, h', ↓reduceDIte]

omit [Fintype V] in
lemma extTwoTwo_compl (G : Multigraph V E) (p : Fin 8 → V)
    (M : PerfMatch 8) {e₁ e₂ e₃ e₄ : Sym2 (Fin 8)}
    (h1 : e₁ ∈ M.pairs) (h2 : e₂ ∈ M.pairs) (h3 : e₃ ∈ M.pairs) (h4 : e₄ ∈ M.pairs)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) :
    extTwoTwoParity G p M e₁ e₂ = extTwoTwoParity G p M e₃ e₄ := by
  unfold extTwoTwoParity
  by_cases hlf : Multigraph.IsLoopFree p M
  · simp only [hlf, h1, h2, h3, h4, h12, h34, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    rw [twoTwoSplitDecomps_compl G p M hlf
      (show (⟨e₁, h1⟩ : {e // e ∈ M.pairs}) ≠ ⟨e₂, h2⟩ from fun h => h12 (congrArg Subtype.val h))
      (show (⟨e₁, h1⟩ : {e // e ∈ M.pairs}) ≠ ⟨e₃, h3⟩ from fun h => h13 (congrArg Subtype.val h))
      (show (⟨e₁, h1⟩ : {e // e ∈ M.pairs}) ≠ ⟨e₄, h4⟩ from fun h => h14 (congrArg Subtype.val h))
      (show (⟨e₂, h2⟩ : {e // e ∈ M.pairs}) ≠ ⟨e₃, h3⟩ from fun h => h23 (congrArg Subtype.val h))
      (show (⟨e₂, h2⟩ : {e // e ∈ M.pairs}) ≠ ⟨e₄, h4⟩ from fun h => h24 (congrArg Subtype.val h))
      (show (⟨e₃, h3⟩ : {e // e ∈ M.pairs}) ≠ ⟨e₄, h4⟩ from fun h => h34 (congrArg Subtype.val h))]
  · have hna : ¬ (Multigraph.IsLoopFree p M ∧ e₁ ∈ M.pairs ∧ e₂ ∈ M.pairs ∧ e₁ ≠ e₂) := fun h => hlf h.1
    have hnb : ¬ (Multigraph.IsLoopFree p M ∧ e₃ ∈ M.pairs ∧ e₄ ∈ M.pairs ∧ e₃ ≠ e₄) := fun h => hlf h.1
    simp only [hna, hnb, ↓reduceDIte]

end LocalEightCut

/-! ### Section 3: Exact Finite Parity-Incompatibility Model (`EightCutParityModel`) -/

/-- Necessary parity and support constraints for a putative counterexample,
before imposing any matching restriction on the support graphs. -/
structure EightCutParityData where
  xX : PerfMatch 8 → Bool
  xY : PerfMatch 8 → Bool
  sX : PerfMatch 8 → Sym2 (Fin 8) → Bool
  sY : PerfMatch 8 → Sym2 (Fin 8) → Bool
  yX : PerfMatch 8 → Sym2 (Fin 8) → Sym2 (Fin 8) → Bool
  yY : PerfMatch 8 → Sym2 (Fin 8) → Sym2 (Fin 8) → Bool
  supX : Finset (Sym2 (Fin 8))
  supY : Finset (Sym2 (Fin 8))
  twoCovX : (Fin 4 ↪ Fin 8) → PerfMatch 4 → Bool
  twoCovY : (Fin 4 ↪ Fin 8) → PerfMatch 4 → Bool
  -- Reference filtering (`x_X[P] = 1`, `x_X[μ] = 0` for `μ ≠ P` connected to `Q`, and symmetric)
  hxX_ref : xX P_canon8 = true
  hxX_filt : ∀ μ : PerfMatch 8, μ ≠ P_canon8 → PerfMatch.MatchConnected μ Q_canon8 → xX μ = false
  hxY_ref : xY Q_canon8 = true
  hxY_filt : ∀ ν : PerfMatch 8, ν ≠ Q_canon8 → PerfMatch.MatchConnected ν P_canon8 → xY ν = false
  -- Bilinear GF(2) pairing `x_X^T H x_Y = 1`
  hpairing : Odd (univ.filter fun q : PerfMatch 8 × PerfMatch 8 =>
    PerfMatch.MatchConnected q.1 q.2 ∧ xX q.1 = true ∧ xY q.2 = true).card
  -- Thomason split-parity identities on X and Y
  hsplitX_pair : ∀ (M : PerfMatch 8) {e₁ e₂ : Sym2 (Fin 8)},
    e₁ ∈ M.pairs → e₂ ∈ M.pairs → e₁ ≠ e₂ →
    xor (decide (Odd (univ.filter fun μ : PerfMatch 8 => PerfMatch.MatchConnected μ M ∧ xX μ = true).card))
      (xor (sX M e₁) (xor (sX M e₂) (yX M e₁ e₂))) = false
  hsplitY_pair : ∀ (M : PerfMatch 8) {e₁ e₂ : Sym2 (Fin 8)},
    e₁ ∈ M.pairs → e₂ ∈ M.pairs → e₁ ≠ e₂ →
    xor (decide (Odd (univ.filter fun ν : PerfMatch 8 => PerfMatch.MatchConnected ν M ∧ xY ν = true).card))
      (xor (sY M e₁) (xor (sY M e₂) (yY M e₁ e₂))) = false
  hsplitX_sum : ∀ (M : PerfMatch 8) {e₁ e₂ e₃ e₄ : Sym2 (Fin 8)},
    e₁ ∈ M.pairs → e₂ ∈ M.pairs → e₃ ∈ M.pairs → e₄ ∈ M.pairs →
    e₁ ≠ e₂ → e₁ ≠ e₃ → e₁ ≠ e₄ → e₂ ≠ e₃ → e₂ ≠ e₄ → e₃ ≠ e₄ →
    xor (sX M e₁) (xor (sX M e₂) (xor (sX M e₃) (sX M e₄))) = false
  hsplitY_sum : ∀ (M : PerfMatch 8) {e₁ e₂ e₃ e₄ : Sym2 (Fin 8)},
    e₁ ∈ M.pairs → e₂ ∈ M.pairs → e₃ ∈ M.pairs → e₄ ∈ M.pairs →
    e₁ ≠ e₂ → e₁ ≠ e₃ → e₁ ≠ e₄ → e₂ ≠ e₃ → e₂ ≠ e₄ → e₃ ≠ e₄ →
    xor (sY M e₁) (xor (sY M e₂) (xor (sY M e₃) (sY M e₄))) = false
  hyX_comm : ∀ M e₁ e₂, yX M e₁ e₂ = yX M e₂ e₁
  hyY_comm : ∀ M e₁ e₂, yY M e₁ e₂ = yY M e₂ e₁
  hyX_compl : ∀ (M : PerfMatch 8) {e₁ e₂ e₃ e₄ : Sym2 (Fin 8)},
    e₁ ∈ M.pairs → e₂ ∈ M.pairs → e₃ ∈ M.pairs → e₄ ∈ M.pairs →
    e₁ ≠ e₂ → e₁ ≠ e₃ → e₁ ≠ e₄ → e₂ ≠ e₃ → e₂ ≠ e₄ → e₃ ≠ e₄ →
    yX M e₁ e₂ = yX M e₃ e₄
  hyY_compl : ∀ (M : PerfMatch 8) {e₁ e₂ e₃ e₄ : Sym2 (Fin 8)},
    e₁ ∈ M.pairs → e₂ ∈ M.pairs → e₃ ∈ M.pairs → e₄ ∈ M.pairs →
    e₁ ≠ e₂ → e₁ ≠ e₃ → e₁ ≠ e₄ → e₂ ≠ e₃ → e₂ ≠ e₄ → e₃ ≠ e₄ →
    yY M e₁ e₂ = yY M e₃ e₄
  -- Support implications from nonzero split parities
  hsX_imp : ∀ M e, sX M e = true → e ∈ supX
  hsY_imp : ∀ M e, sY M e = true → e ∈ supY
  hyX_imp : ∀ (M : PerfMatch 8) (e₁ e₂ : Sym2 (Fin 8)) (ι : Fin 4 ↪ Fin 8) (M_L : PerfMatch 4),
    yX M e₁ e₂ = true →
    (∀ k : Fin 4, M.mate (ι k) = ι (M_L.mate k)) →
    M_L.pairs.image (Sym2.map ι) = {e₁, e₂} →
    ∃ μ : PerfMatch 4, μ ≠ M_L ∧ twoCovX ι μ = true
  hyY_imp : ∀ (M : PerfMatch 8) (e₁ e₂ : Sym2 (Fin 8)) (ι : Fin 4 ↪ Fin 8) (M_L : PerfMatch 4),
    yY M e₁ e₂ = true →
    (∀ k : Fin 4, M.mate (ι k) = ι (M_L.mate k)) →
    M_L.pairs.image (Sym2.map ι) = {e₁, e₂} →
    ∃ μ : PerfMatch 4, μ ≠ M_L ∧ twoCovY ι μ = true
  -- No 2-crossing splice and no 4-crossing splice
  hsup_disj : Disjoint supX supY
  htwoCov_excl : ∀ (ι : Fin 4 ↪ Fin 8) (μX μY : PerfMatch 4),
    μX ≠ μY → twoCovX ι μX = true → twoCovY ι μY = false

/-- The support theorem adds the hypothesis that side Y lacks a perfect matching.
The kernel certificates in `EightCutCert.Unsat` rule out precisely this extension. -/
structure EightCutParityModel extends EightCutParityData where
  hY_no_pm : ¬ HasPerfMatch8 supY

/-! ### Section 4: Global `SimpleGraph V` Eight-Cut Setup, Splicing, and Parity Reduction -/

section GlobalEightCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Transport an 8-port path cover along a port permutation `σ : Equiv.Perm (Fin 8)`. -/
lemma transport_isPathCover_fin8 {W F : Type*} [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] (σ : Equiv.Perm (Fin 8))
    (H : Multigraph W F) (q : Fin 8 → W) (μ : PerfMatch 8) (S : Finset F)
    (hP : H.IsPathCover (m := 4) q μ S) :
    H.IsPathCover (m := 4) (fun k => q (σ.symm k)) (μ.permute σ) S := by
  refine ⟨fun v => ?_, fun k => ?_, fun v => ?_⟩
  · have hpm : Multigraph.portMult (fun k => q (σ.symm k)) v = Multigraph.portMult q v := by
      unfold Multigraph.portMult
      refine Finset.card_bij (fun k _ => σ.symm k) ?_ ?_ ?_
      · intro k hk; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
      · intro a _ b _ h; exact σ.symm.injective h
      · intro k hk; exact ⟨σ k, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hk).2⟩, by simp⟩
    rw [hpm]; exact hP.1 v
  · simp only [PerfMatch.permute, Equiv.symm_apply_apply]; exact hP.2.1 (σ.symm k)
  · obtain ⟨k, hk⟩ := hP.2.2 v; exact ⟨σ k, by simpa using hk⟩

private lemma cutPort_exists (G : SimpleGraph V) (X : Finset V)
    (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X}) (k : Fin 8) :
    ∃ (x : {v : V // v ∈ X}) (y : {v : V // v ∈ Xᶜ}), (eCut k).1 = s(x.1, y.1) := by
  have heK := (eCut k).2
  rcases (mem_filter.mp heK).2 with ⟨⟨x, hxX, hxe⟩, ⟨y, hyY, hye⟩⟩
  have heG : (eCut k).1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp heK).1
  have hend := (Multigraph.ofSimpleGraph G).ends_eq_mk_other ⟨(eCut k).1, heG⟩ x hxe
  change (eCut k).1 = s(x, _) at hend
  have hxy : x ≠ y := fun h => (mem_compl.mp hyY) (h ▸ hxX)
  have hother : (Multigraph.ofSimpleGraph G).other ⟨(eCut k).1, heG⟩ x hxe = y := by
    rw [hend, Sym2.mem_iff] at hye
    exact (hye.resolve_left hxy.symm).symm
  exact ⟨⟨x, hxX⟩, ⟨y, hyY⟩, by rw [hend, hother]⟩

/-- Given a cut-edge labeling `eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X}` of a cut of size 8
in `G`, extract the unique endpoint of cut edge `k` in `X`. -/
private noncomputable def cutPortIn (G : SimpleGraph V) (X : Finset V)
    (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X}) (k : Fin 8) : {v : V // v ∈ X} :=
  Classical.choose (cutPort_exists G X eCut k)

/-- Unique endpoint of cut edge `k` in `Xᶜ`. -/
private noncomputable def cutPortOut (G : SimpleGraph V) (X : Finset V)
    (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X}) (k : Fin 8) : {v : V // v ∈ Xᶜ} :=
  Classical.choose (Classical.choose_spec (cutPort_exists G X eCut k))

private lemma cutPort_eq (G : SimpleGraph V) (X : Finset V)
    (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X}) (k : Fin 8) :
    (eCut k).1 = s((cutPortIn G X eCut k).1, (cutPortOut G X eCut k).1) :=
  Classical.choose_spec (Classical.choose_spec (cutPort_exists G X eCut k))

/-- **Singleton support graph** on `Fin 8` for side `X` relative to a cut-edge labeling `eCut`:
contains every unordered pair `s(a, b)` (`a ≠ b`) admitting a spanning 1-path cover on `X` between
`pX a` and `pX b` whose complement inside `internalEdges G X` is a spanning 3-path cover on the
other 6 ports. -/
noncomputable def sideSingletonSupportGraph (G : SimpleGraph V) (X : Finset V)
    (hX : X.Nonempty) (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X}) :
    Finset (Sym2 (Fin 8)) :=
  let vX : {v : V // v ∈ X} := ⟨Classical.choose hX, Classical.choose_spec hX⟩
  let GX := sideMultigraph G X (internalEdges G X) (Subset.refl _) vX
  let pX := cutPortIn G X eCut
  allPairs8.filter fun e => ∃ a b : Fin 8, e = s(a, b) ∧ HasSingletonSupport GX pX a b

/-- Singleton support graph on `Fin 8` for side `Xᶜ` relative to `eCut`. -/
noncomputable def otherSideSingletonSupportGraph (G : SimpleGraph V) (X : Finset V)
    (hY : Xᶜ.Nonempty) (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X}) :
    Finset (Sym2 (Fin 8)) :=
  let vY : {v : V // v ∈ Xᶜ} := ⟨Classical.choose hY, Classical.choose_spec hY⟩
  let GY := sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) vY
  let pY := cutPortOut G X eCut
  allPairs8.filter fun e => ∃ a b : Fin 8, e = s(a, b) ∧ HasSingletonSupport GY pY a b

/-- **Literal 2-crossing splicing**: any common pair `s(a, b)` in both singleton support graphs
splices directly to a Hamilton cycle `H` of `G` crossing `cutEdges G X` in exactly 2 edges. -/
theorem eightCut_twoCrossing_splice (G : SimpleGraph V) (X : Finset V)
    (hX : X.Nonempty) (hY : Xᶜ.Nonempty)
    (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X})
    {e : Sym2 (Fin 8)}
    (heX : e ∈ sideSingletonSupportGraph G X hX eCut)
    (heY : e ∈ otherSideSingletonSupportGraph G X hY eCut) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ (H ∩ cutEdges G X).card = 2 := by
  let vX : {v : V // v ∈ X} := ⟨Classical.choose hX, Classical.choose_spec hX⟩
  let vY : {v : V // v ∈ Xᶜ} := ⟨Classical.choose hY, Classical.choose_spec hY⟩
  let pX := cutPortIn G X eCut
  let pY := cutPortOut G X eCut
  have hp_eq := cutPort_eq G X eCut
  have hc_edge : ∀ k : Fin 8, s((pX k).1, (pY k).1) ∈ G.edgeSet := fun k => by
    rw [← hp_eq k]; exact SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (eCut k).2).1
  have hc_inj : Function.Injective (fun k : Fin 8 => s((pX k).1, (pY k).1)) := fun a b h =>
    eCut.injective (Subtype.ext ((hp_eq a).trans (h.trans (hp_eq b).symm)))
  rcases (mem_filter.mp heX).2 with ⟨a, b, rfl, hSX⟩
  rcases (mem_filter.mp heY).2 with ⟨c, d, hcd, hSY⟩
  have hSY_ab : HasSingletonSupport (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) vY) pY a b := by
    rcases Sym2.eq_iff.mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hSY
    · exact hSY.symm
  rcases hSX with ⟨hab, SX, ιX, _, _, hX0, hX1, _, hPX, _⟩
  rcases hSY_ab with ⟨_, SY, ιY, _, _, hY0, hY1, _, hPY, _⟩
  have hι_eq : ιX = ιY := by
    apply Function.Embedding.ext
    intro ⟨k, hk⟩
    by_cases h0 : k = 0
    · subst h0; exact hX0.trans hY0.symm
    · have h1 : k = 1 := by omega
      subst h1; exact hX1.trans hY1.symm
  subst hι_eq
  obtain ⟨hHam, hCut⟩ := splice_pathCovers (r := 1) (by omega) G X
    (internalEdges G X) (internalEdges G Xᶜ) (Subset.refl _) (Subset.refl _)
    vX vY (pX ∘ ιX) (pY ∘ ιX) (fun k => hc_edge (ιX k))
    (fun x y h => ιX.injective (hc_inj h)) hPX hPY (PerfMatch.matchConnected_fin2 perfMatch2 perfMatch2)
  refine ⟨_, hHam, ?_⟩
  rw [hCut]
  have hinj : Function.Injective (fun k : Fin 2 => s(((pX ∘ ιX) k).1, ((pY ∘ ιX) k).1)) :=
    fun x y h => ιX.injective (hc_inj h)
  rw [Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- **Literal 4-crossing splicing**: any 4-label block `ι : Fin 4 ↪ Fin 8` with two UNEQUAL
spanning 2-path cover matchings `μX ≠ μY` on `X` and `Xᶜ` splices directly to a Hamilton cycle
`H` of `G` crossing `cutEdges G X` in exactly 4 edges. -/
theorem eightCut_fourCrossing_splice (G : SimpleGraph V) (X : Finset V)
    (hX : X.Nonempty) (hY : Xᶜ.Nonempty)
    (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X})
    (ι : Fin 4 ↪ Fin 8) {μX μY : PerfMatch 4} (hne : μX ≠ μY)
    (hX2 : HasTwoCoverSupport (sideMultigraph G X (internalEdges G X) (Subset.refl _)
      ⟨Classical.choose hX, Classical.choose_spec hX⟩) (cutPortIn G X eCut) ι μX)
    (hY2 : HasTwoCoverSupport (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _)
      ⟨Classical.choose hY, Classical.choose_spec hY⟩) (cutPortOut G X eCut) ι μY) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ (H ∩ cutEdges G X).card = 4 := by
  let vX : {v : V // v ∈ X} := ⟨Classical.choose hX, Classical.choose_spec hX⟩
  let vY : {v : V // v ∈ Xᶜ} := ⟨Classical.choose hY, Classical.choose_spec hY⟩
  let pX := cutPortIn G X eCut
  let pY := cutPortOut G X eCut
  have hp_eq := cutPort_eq G X eCut
  have hc_edge : ∀ k : Fin 8, s((pX k).1, (pY k).1) ∈ G.edgeSet := fun k => by
    rw [← hp_eq k]; exact SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (eCut k).2).1
  have hc_inj : Function.Injective (fun k : Fin 8 => s((pX k).1, (pY k).1)) := fun a b h =>
    eCut.injective (Subtype.ext ((hp_eq a).trans (h.trans (hp_eq b).symm)))
  obtain ⟨SX, hPX⟩ := hX2
  obtain ⟨SY, hPY⟩ := hY2
  obtain ⟨hHam, hCut⟩ := splice_pathCovers (r := 2) (by omega) G X
    (internalEdges G X) (internalEdges G Xᶜ) (Subset.refl _) (Subset.refl _)
    vX vY (pX ∘ ι) (pY ∘ ι) (fun k => hc_edge (ι k))
    (fun x y h => ι.injective (hc_inj h)) hPX hPY ((PerfMatch.matchConnected_fin4_iff μX μY).mpr hne)
  refine ⟨_, hHam, ?_⟩
  rw [hCut]
  have hinj : Function.Injective (fun k : Fin 4 => s(((pX ∘ ι) k).1, ((pY ∘ ι) k).1)) :=
    fun x y h => ι.injective (hc_inj h)
  rw [Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- **Complement-support reduction**: if `G` has no 2-crossing Hamilton cycle, then the singleton
support graphs of `X` and `Xᶜ` are disjoint, so `¬ HasPerfMatch8 (allPairs8 \ SupX)` immediately
implies `¬ HasPerfMatch8 SupY` (and symmetrically). -/
theorem eightCut_complement_implies_other_side (G : SimpleGraph V) (X : Finset V)
    (hX : X.Nonempty) (hY : Xᶜ.Nonempty)
    (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X})
    (hno2 : ∀ H : Finset (Sym2 V), IsHamiltonCycleEdges G H → (H ∩ cutEdges G X).card ≠ 2) :
    Disjoint (sideSingletonSupportGraph G X hX eCut) (otherSideSingletonSupportGraph G X hY eCut) ∧
    (¬ HasPerfMatch8 (allPairs8 \ sideSingletonSupportGraph G X hX eCut) →
      ¬ HasPerfMatch8 (otherSideSingletonSupportGraph G X hY eCut)) ∧
    (¬ HasPerfMatch8 (allPairs8 \ otherSideSingletonSupportGraph G X hY eCut) →
      ¬ HasPerfMatch8 (sideSingletonSupportGraph G X hX eCut)) := by
  have hdisj : Disjoint (sideSingletonSupportGraph G X hX eCut)
      (otherSideSingletonSupportGraph G X hY eCut) := by
    rw [Finset.disjoint_left]
    intro e heX heY
    obtain ⟨H, hH, h2⟩ := eightCut_twoCrossing_splice G X hX hY eCut heX heY
    exact hno2 H hH h2
  refine ⟨hdisj, ?_, ?_⟩
  · intro hno ⟨M, hMY⟩
    apply hno; refine ⟨M, ?_⟩
    intro e he
    exact mem_sdiff.mpr ⟨perfMatch8_pairs_subset_allPairs8 M he,
      fun hmX => Finset.disjoint_left.mp hdisj hmX (hMY he)⟩
  · intro hno ⟨M, hMX⟩
    apply hno; refine ⟨M, ?_⟩
    intro e he
    exact mem_sdiff.mpr ⟨perfMatch8_pairs_subset_allPairs8 M he,
      fun hmY => Finset.disjoint_left.mp hdisj (hMX he) hmY⟩

/-- Keep the provenance of both 2+2 split tables. This permits comparing
different completions on the same internal edge sets. -/
theorem eightCut_to_realized_data (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    (R B_X B_Y : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R)
    (hBX : IsCycleOn G X B_X) (hBY : IsCycleOn G Xᶜ B_Y)
    (hdisjX : Disjoint R B_X) (hdisjY : Disjoint R B_Y)
    (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X})
    (hnoAll8 : ∀ R' : Finset (Sym2 V), IsHamiltonCycleEdges G R' →
      R' ∩ cutEdges G X = cutEdges G X → R' = R)
    (hno2 : ∀ H : Finset (Sym2 V), IsHamiltonCycleEdges G H → (H ∩ cutEdges G X).card ≠ 2)
    (hno4 : ∀ H : Finset (Sym2 V), IsHamiltonCycleEdges G H → (H ∩ cutEdges G X).card ≠ 4) :
    let GX := sideMultigraph G X (internalEdges G X) (Subset.refl _)
      ⟨Classical.choose hBX.1, Classical.choose_spec hBX.1⟩
    let GY := sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _)
      ⟨Classical.choose hBY.1, Classical.choose_spec hBY.1⟩
    ∃ (m : EightCutParityData) (p : Fin 8 → {v : V // v ∈ X}) (S : Finset {e // e ∈ internalEdges G X}),
      GX.IsPathCover (m := 4) p P_canon8 S ∧ GX.IsHamiltonCycle Sᶜ ∧
      (∀ a b, HasSingletonSupport GX p a b → s(a, b) ∈ m.supX) ∧
      (∀ ι μ, HasTwoCoverSupport GX p ι μ → m.twoCovX ι μ = true) ∧
      (¬ HasPerfMatch8 (otherSideSingletonSupportGraph G X hBY.1 eCut) → ¬ HasPerfMatch8 m.supY) ∧
      m.yX = extTwoTwoParity GX p ∧
      ∃ q : Fin 8 → {v : V // v ∈ Xᶜ}, m.yY = extTwoTwoParity GY q ∧
        ∀ ι μ, HasTwoCoverSupport GY q ι μ → m.twoCovY ι μ = true := by
  obtain ⟨_, hcut_subR, hdegX4, hdegY4, hsdiffX, hsdiffY⟩ :=
    twoCycle_decomp_edges G hreg hR hBX hBY hdisjX hdisjY
  let vX : {v : V // v ∈ X} := ⟨Classical.choose hBX.1, Classical.choose_spec hBX.1⟩
  let vY : {v : V // v ∈ Xᶜ} := ⟨Classical.choose hBY.1, Classical.choose_spec hBY.1⟩
  have hcardX3 : 3 ≤ Fintype.card {v : V // v ∈ X} := by rw [Fintype.card_coe]; exact hBX.card_ge_three
  have hcardY3 : 3 ≤ Fintype.card {v : V // v ∈ Xᶜ} := by rw [Fintype.card_coe]; exact hBY.card_ge_three
  let pX0 := cutPortIn G X eCut
  let pY0 := cutPortOut G X eCut
  have hp0_eq := cutPort_eq G X eCut
  have hc0_edge : ∀ k : Fin 8, s((pX0 k).1, (pY0 k).1) ∈ G.edgeSet := fun k => by
    rw [← hp0_eq k]; exact SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (eCut k).2).1
  have hc0_inj : Function.Injective (fun k : Fin 8 => s((pX0 k).1, (pY0 k).1)) := fun a b h =>
    eCut.injective (Subtype.ext ((hp0_eq a).trans (h.trans (hp0_eq b).symm)))
  have hcut0_img : cutEdges G X = univ.image fun k : Fin 8 => s((pX0 k).1, (pY0 k).1) := by
    ext e; simp only [mem_image, mem_univ, true_and]
    constructor
    · intro he; exact ⟨eCut.symm ⟨e, he⟩, by rw [← hp0_eq, Equiv.apply_symm_apply]⟩
    · rintro ⟨k, rfl⟩; rw [← hp0_eq k]; exact (eCut k).2
  let E_X := internalEdges G X
  let E_Y := internalEdges G Xᶜ
  let GX := sideMultigraph G X E_X (Subset.refl _) vX
  let GY := sideMultigraph G Xᶜ E_Y (Subset.refl _) vY
  -- Restrict `R` to obtain connected reference matchings `(P0_X, P0_Y)`, then relabel by `σ`!
  have hRcut0 : R ∩ cutEdges G X = univ.image fun k : Fin 8 => s((pX0 k).1, (pY0 k).1) := by
    rw [← hcut0_img, Finset.inter_eq_right.mpr hcut_subR]
  obtain ⟨P0_X, P0_Y, hRX0, hRY0, hP0conn⟩ :=
    restrict_isHamiltonCycleEdges (r := 4) (by omega) G X E_X E_Y (Subset.refl _) (Subset.refl _)
      vX vY pX0 pY0 hc0_inj hR hRcut0 inter_subset_right inter_subset_right
  obtain ⟨σ, hσX, hσY⟩ := exists_perm_canonical_fin8 hP0conn
  -- Relabeled cut bijection `eCut' := σ.symm.trans eCut` and ports `pX := pX0 ∘ σ.symm`, `pY := pY0 ∘ σ.symm`!
  let pX : Fin 8 → {v : V // v ∈ X} := fun k => pX0 (σ.symm k)
  let pY : Fin 8 → {v : V // v ∈ Xᶜ} := fun k => pY0 (σ.symm k)
  have hc_edge : ∀ k : Fin 8, s((pX k).1, (pY k).1) ∈ G.edgeSet := fun k => hc0_edge (σ.symm k)
  have hc_inj : Function.Injective (fun k : Fin 8 => s((pX k).1, (pY k).1)) := fun a b h =>
    σ.symm.injective (hc0_inj h)
  have hcut_img : cutEdges G X = univ.image fun k : Fin 8 => s((pX k).1, (pY k).1) := by
    rw [hcut0_img]; ext e; simp only [mem_image, mem_univ, true_and, pX, pY]
    exact ⟨fun ⟨k, hk⟩ => ⟨σ k, by simpa using hk⟩, fun ⟨k, hk⟩ => ⟨σ.symm k, hk⟩⟩
  -- Degree identities `GX.deg univ x + portMult pX x = 4` and same for `Y`:
  have hGX_deg : ∀ x : {v : V // v ∈ X}, GX.deg univ x + Multigraph.portMult pX x = 4 := by
    intro x
    rw [sideMultigraph_deg]
    have hmap : (univ : Finset {e : Sym2 V // e ∈ E_X}).map ⟨Subtype.val, Subtype.val_injective⟩ = E_X := by
      ext e; simp
    have hpm : Multigraph.portMult pX x = edgeSetDeg (cutEdges G X) x.1 := by
      rw [hcut_img]; unfold Multigraph.portMult edgeSetDeg
      refine Finset.card_bij (fun k _ => s((pX k).1, (pY k).1)) ?_ ?_ ?_
      · intro k hk; exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ k), by rw [(mem_filter.mp hk).2]; simp⟩
      · intro a _ b _ h; exact hc_inj h
      · intro e he
        rcases mem_filter.mp he with ⟨hm, hxe⟩
        rcases mem_image.mp hm with ⟨k, _, rfl⟩
        rw [Sym2.mem_iff] at hxe
        rcases hxe with h1 | h2
        · exact ⟨k, mem_filter.mpr ⟨mem_univ _, Subtype.ext h1.symm⟩, rfl⟩
        · exact absurd (h2 ▸ x.2) (mem_compl.mp (pY k).2)
    rw [hmap, hpm]; exact hdegX4 x.1 x.2
  have hGY_deg : ∀ y : {v : V // v ∈ Xᶜ}, GY.deg univ y + Multigraph.portMult pY y = 4 := by
    intro y
    rw [sideMultigraph_deg]
    have hmap : (univ : Finset {e : Sym2 V // e ∈ E_Y}).map ⟨Subtype.val, Subtype.val_injective⟩ = E_Y := by
      ext e; simp
    have hpm : Multigraph.portMult pY y = edgeSetDeg (cutEdges G X) y.1 := by
      rw [hcut_img]; unfold Multigraph.portMult edgeSetDeg
      refine Finset.card_bij (fun k _ => s((pX k).1, (pY k).1)) ?_ ?_ ?_
      · intro k hk; exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ k), by rw [(mem_filter.mp hk).2]; simp⟩
      · intro a _ b _ h; exact hc_inj h
      · intro e he
        rcases mem_filter.mp he with ⟨hm, hye⟩
        rcases mem_image.mp hm with ⟨k, _, rfl⟩
        rw [Sym2.mem_iff] at hye
        rcases hye with h1 | h2
        · exact absurd (h1 ▸ (pX k).2) (mem_compl.mp y.2)
        · exact ⟨k, mem_filter.mpr ⟨mem_univ _, Subtype.ext h2.symm⟩, rfl⟩
    rw [hmap, hpm]; exact hdegY4 y.1 y.2
  -- Transport `R_X`, `R_Y` covers to `(pX, P_canon8)` and `(pY, Q_canon8)`!
  set R_X : Finset {e : Sym2 V // e ∈ E_X} := univ.filter fun e => e.1 ∈ R
  set R_Y : Finset {e : Sym2 V // e ∈ E_Y} := univ.filter fun e => e.1 ∈ R
  have hRX_cov : GX.IsPathCover (m := 4) pX P_canon8 R_X :=
    hσX ▸ transport_isPathCover_fin8 σ GX pX0 P0_X R_X hRX0
  have hRY_cov : GY.IsPathCover (m := 4) pY Q_canon8 R_Y :=
    hσY ▸ transport_isPathCover_fin8 σ GY pY0 P0_Y R_Y hRY0
  have hRXc_eq : R_Xᶜ = univ.filter fun e : {e : Sym2 V // e ∈ E_X} => e.1 ∈ B_X := by
    ext e; simp only [R_X, mem_compl, mem_filter, mem_univ, true_and]
    constructor
    · intro hnotR; by_contra hnotB
      have hm : e.1 ∈ E_X \ B_X := mem_sdiff.mpr ⟨e.2, hnotB⟩
      rw [hsdiffX] at hm; exact hnotR (mem_inter.mp hm).1
    · intro hB hR'; exact Finset.disjoint_left.mp hdisjX hR' hB
  have hRYc_eq : R_Yᶜ = univ.filter fun e : {e : Sym2 V // e ∈ E_Y} => e.1 ∈ B_Y := by
    ext e; simp only [R_Y, mem_compl, mem_filter, mem_univ, true_and]
    constructor
    · intro hnotR; by_contra hnotB
      have hm : e.1 ∈ E_Y \ B_Y := mem_sdiff.mpr ⟨e.2, hnotB⟩
      rw [hsdiffY] at hm; exact hnotR (mem_inter.mp hm).1
    · intro hB hR'; exact Finset.disjoint_left.mp hdisjY hR' hB
  have hRXc_ham : GX.IsHamiltonCycle R_Xᶜ := hRXc_eq ▸ hBX.isHamiltonCycle_side vX hBX.2.1
  have hRYc_ham : GY.IsHamiltonCycle R_Yᶜ := hRYc_eq ▸ hBY.isHamiltonCycle_side vY hBY.2.1
  -- Uniqueness of compatible all-8 pairs: ANY `(S_X, S_Y)` splicing via connected `(μ, ν)` equals `(R_X, R_Y)`!
  have hpair_unique : ∀ (μ ν : PerfMatch 8) (S_X : Finset {e : Sym2 V // e ∈ E_X})
      (S_Y : Finset {e : Sym2 V // e ∈ E_Y}),
      PerfMatch.MatchConnected μ ν →
      GX.IsPathCover (m := 4) pX μ S_X → GY.IsPathCover (m := 4) pY ν S_Y →
      S_X = R_X ∧ S_Y = R_Y ∧ μ = P_canon8 ∧ ν = Q_canon8 := by
    intro μ ν S_X S_Y hconn hPX hPY
    obtain ⟨hHam, hCutH⟩ := splice_pathCovers (r := 4) (by omega) G X E_X E_Y
      (Subset.refl _) (Subset.refl _) vX vY pX pY hc_edge hc_inj hPX hPY hconn
    have hEqR := hnoAll8 _ hHam (hCutH.trans hcut_img.symm)
    have hSX_eq : S_X = R_X := by
      ext e; simp only [R_X, mem_filter, mem_univ, true_and]
      constructor
      · intro heS; rw [← hEqR]
        exact mem_union_left _ (mem_union_left _ (mem_map.mpr ⟨e, heS, rfl⟩))
      · intro heR; rw [← hEqR] at heR
        rcases mem_union.mp heR with hXY | hK
        · rcases mem_union.mp hXY with hX | hY
          · rcases mem_map.mp hX with ⟨e', he', hval⟩; exact (Subtype.ext hval) ▸ he'
          · rcases mem_map.mp hY with ⟨e', _, hval⟩
            exfalso
            have heG : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp e.2).1
            rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e.1, heG⟩ with ⟨a, _, _, hend⟩
            change e.1 = s(a, _) at hend
            have haX := (mem_filter.mp e.2).2 a (by simp [hend])
            have haY := (mem_filter.mp e'.2).2 a (by change e'.1 = e.1 at hval; rw [hval, hend]; simp)
            exact (mem_compl.mp haY) haX
        · rcases mem_image.mp hK with ⟨k, _, hk⟩
          exfalso
          have haX := (mem_filter.mp e.2).2 (pY k).1 (by rw [← hk]; simp)
          exact (mem_compl.mp (pY k).2) haX
    have hSY_eq : S_Y = R_Y := by
      ext e; simp only [R_Y, mem_filter, mem_univ, true_and]
      constructor
      · intro heS; rw [← hEqR]
        exact mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨e, heS, rfl⟩))
      · intro heR; rw [← hEqR] at heR
        rcases mem_union.mp heR with hXY | hK
        · rcases mem_union.mp hXY with hX | hY
          · rcases mem_map.mp hX with ⟨e', _, hval⟩
            exfalso
            have heG : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp e.2).1
            rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e.1, heG⟩ with ⟨a, _, _, hend⟩
            change e.1 = s(a, _) at hend
            have haY := (mem_filter.mp e.2).2 a (by simp [hend])
            have haX := (mem_filter.mp e'.2).2 a (by change e'.1 = e.1 at hval; rw [hval, hend]; simp)
            exact (mem_compl.mp haY) haX
          · rcases mem_map.mp hY with ⟨e', he', hval⟩; exact (Subtype.ext hval) ▸ he'
        · rcases mem_image.mp hK with ⟨k, _, hk⟩
          exfalso
          have haY := (mem_filter.mp e.2).2 (pX k).1 (by rw [← hk]; simp)
          exact (mem_compl.mp haY) (pX k).2
    exact ⟨hSX_eq, hSY_eq, (hSX_eq ▸ hPX).unique_matching hRX_cov, (hSY_eq ▸ hPY).unique_matching hRY_cov⟩
  -- Reference parities `xX[P] = 1`, `xX` filtered, `xY[Q] = 1`, `xY` filtered:
  have hxX_ref : sideParity8 GX pX P_canon8 = true := by
    unfold sideParity8; rw [decide_eq_true_iff]
    have hset : (univ.filter fun S : Finset {e : Sym2 V // e ∈ E_X} =>
        GX.IsPathCover (m := 4) pX P_canon8 S ∧ GX.IsHamiltonCycle Sᶜ) = {R_X} := by
      ext S; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨hP, _⟩ => (hpair_unique P_canon8 Q_canon8 S R_Y matchConnected_canon8 hP hRY_cov).1,
             fun h => h ▸ ⟨hRX_cov, hRXc_ham⟩⟩
    rw [hset, card_singleton]; exact odd_one
  have hxX_filt : ∀ μ : PerfMatch 8, μ ≠ P_canon8 → PerfMatch.MatchConnected μ Q_canon8 →
      sideParity8 GX pX μ = false := by
    intro μ hne hmc; unfold sideParity8; rw [decide_eq_false_iff_not]
    have hset : (univ.filter fun S : Finset {e : Sym2 V // e ∈ E_X} =>
        GX.IsPathCover (m := 4) pX μ S ∧ GX.IsHamiltonCycle Sᶜ) = ∅ := by
      rw [filter_eq_empty_iff]; intro S _ ⟨hP, _⟩
      exact hne (hpair_unique μ Q_canon8 S R_Y hmc hP hRY_cov).2.2.1
    rw [hset, card_empty]; simp
  have hxY_ref : sideParity8 GY pY Q_canon8 = true := by
    unfold sideParity8; rw [decide_eq_true_iff]
    have hset : (univ.filter fun S : Finset {e : Sym2 V // e ∈ E_Y} =>
        GY.IsPathCover (m := 4) pY Q_canon8 S ∧ GY.IsHamiltonCycle Sᶜ) = {R_Y} := by
      ext S; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨hP, _⟩ => (hpair_unique P_canon8 Q_canon8 R_X S matchConnected_canon8 hRX_cov hP).2.1,
             fun h => h ▸ ⟨hRY_cov, hRYc_ham⟩⟩
    rw [hset, card_singleton]; exact odd_one
  have hxY_filt : ∀ ν : PerfMatch 8, ν ≠ Q_canon8 → PerfMatch.MatchConnected ν P_canon8 →
      sideParity8 GY pY ν = false := by
    intro ν hne hmc; unfold sideParity8; rw [decide_eq_false_iff_not]
    have hset : (univ.filter fun S : Finset {e : Sym2 V // e ∈ E_Y} =>
        GY.IsPathCover (m := 4) pY ν S ∧ GY.IsHamiltonCycle Sᶜ) = ∅ := by
      rw [filter_eq_empty_iff]; intro S _ ⟨hP, _⟩
      exact hne (hpair_unique P_canon8 ν R_X S (PerfMatch.matchConnected_symm hmc) hRX_cov hP).2.2.2
    rw [hset, card_empty]; simp
  -- Bilinear GF(2) pairing `x_X^T H x_Y = 1`!
  have hpairing : Odd (univ.filter fun q : PerfMatch 8 × PerfMatch 8 =>
      PerfMatch.MatchConnected q.1 q.2 ∧
      sideParity8 GX pX q.1 = true ∧ sideParity8 GY pY q.2 = true).card := by
    let cntX (μ : PerfMatch 8) : ℕ :=
      (univ.filter fun S : Finset {e : Sym2 V // e ∈ E_X} =>
        GX.IsPathCover (m := 4) pX μ S ∧ GX.IsHamiltonCycle Sᶜ).card
    let cntY (ν : PerfMatch 8) : ℕ :=
      (univ.filter fun S : Finset {e : Sym2 V // e ∈ E_Y} =>
        GY.IsPathCover (m := 4) pY ν S ∧ GY.IsHamiltonCycle Sᶜ).card
    -- Total count `∑_{q, MatchConnected q.1 q.2} cntX q.1 * cntY q.2 = 1` (unique term `((P, Q), (R_X, R_Y))`)!
    have hsum1 : ∑ q ∈ univ.filter (fun q : PerfMatch 8 × PerfMatch 8 => PerfMatch.MatchConnected q.1 q.2),
        cntX q.1 * cntY q.2 = 1 := by
      have hterm : ∀ q ∈ univ.filter (fun q : PerfMatch 8 × PerfMatch 8 => PerfMatch.MatchConnected q.1 q.2),
          q ≠ (P_canon8, Q_canon8) → cntX q.1 * cntY q.2 = 0 := by
        intro q hq hne
        by_contra hpos
        have hx0 : 0 < cntX q.1 := Nat.pos_of_ne_zero fun h => hpos (by simp [h])
        have hy0 : 0 < cntY q.2 := Nat.pos_of_ne_zero fun h => hpos (by simp [h])
        obtain ⟨SX, hSX⟩ := Finset.card_pos.mp hx0
        obtain ⟨SY, hSY⟩ := Finset.card_pos.mp hy0
        have hres := hpair_unique q.1 q.2 SX SY (mem_filter.mp hq).2 (mem_filter.mp hSX).2.1 (mem_filter.mp hSY).2.1
        exact hne (Prod.ext hres.2.2.1 hres.2.2.2)
      rw [Finset.sum_eq_single (P_canon8, Q_canon8) hterm
        (fun h => absurd (mem_filter.mpr ⟨mem_univ (P_canon8, Q_canon8), matchConnected_canon8⟩) h)]
      have hcX1 : cntX P_canon8 = 1 := by
        have hset : (univ.filter fun S : Finset {e : Sym2 V // e ∈ E_X} =>
            GX.IsPathCover (m := 4) pX P_canon8 S ∧ GX.IsHamiltonCycle Sᶜ) = {R_X} := by
          ext S; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun ⟨hP, _⟩ => (hpair_unique P_canon8 Q_canon8 S R_Y matchConnected_canon8 hP hRY_cov).1,
                 fun h => h ▸ ⟨hRX_cov, hRXc_ham⟩⟩
        dsimp only [cntX]; rw [hset, card_singleton]
      have hcY1 : cntY Q_canon8 = 1 := by
        have hset : (univ.filter fun S : Finset {e : Sym2 V // e ∈ E_Y} =>
            GY.IsPathCover (m := 4) pY Q_canon8 S ∧ GY.IsHamiltonCycle Sᶜ) = {R_Y} := by
          ext S; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun ⟨hP, _⟩ => (hpair_unique P_canon8 Q_canon8 R_X S matchConnected_canon8 hRX_cov hP).2.1,
                 fun h => h ▸ ⟨hRY_cov, hRYc_ham⟩⟩
        dsimp only [cntY]; rw [hset, card_singleton]
      rw [hcX1, hcY1]
    have hsum_mod : ∀ (U : Finset (PerfMatch 8 × PerfMatch 8)) (f : PerfMatch 8 × PerfMatch 8 → ℕ),
        (∑ u ∈ U, f u) % 2 = (U.filter fun u => Odd (f u)).card % 2 := by
      intro U f
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [sum_insert ha, filter_insert]
        by_cases hodd : Odd (f a)
        · simp only [hodd, ↓reduceIte, card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1)]
          rcases hodd with ⟨k, hk⟩; omega
        · simp only [hodd, ↓reduceIte]
          have hev : f a % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one (f a) with h0 | h1
            · exact h0
            · exact absurd (Nat.odd_iff.mpr h1) hodd
          omega
    have hmod := hsum_mod (univ.filter fun q : PerfMatch 8 × PerfMatch 8 => PerfMatch.MatchConnected q.1 q.2)
      (fun q => cntX q.1 * cntY q.2)
    rw [hsum1] at hmod
    have hfilt : ((univ.filter fun q : PerfMatch 8 × PerfMatch 8 => PerfMatch.MatchConnected q.1 q.2).filter
        fun q => Odd (cntX q.1 * cntY q.2)) =
        (univ.filter fun q : PerfMatch 8 × PerfMatch 8 =>
          PerfMatch.MatchConnected q.1 q.2 ∧
          sideParity8 GX pX q.1 = true ∧ sideParity8 GY pY q.2 = true) := by
      ext q; simp only [mem_filter, mem_univ, true_and, Nat.odd_mul, sideParity8, decide_eq_true_iff, cntX, cntY]
    rw [hfilt] at hmod
    exact Nat.odd_iff.mpr hmod.symm
  -- Relabeled singleton supports `supX`, `supY` and 2-cover indicators `twoCovX`, `twoCovY`:
  let supX : Finset (Sym2 (Fin 8)) :=
    allPairs8.filter fun e => ∃ a b : Fin 8, e = s(a, b) ∧ HasSingletonSupport GX pX a b
  let supY : Finset (Sym2 (Fin 8)) :=
    allPairs8.filter fun e => ∃ a b : Fin 8, e = s(a, b) ∧ HasSingletonSupport GY pY a b
  let twoCovX : (Fin 4 ↪ Fin 8) → PerfMatch 4 → Bool :=
    fun ι μ => decide (HasTwoCoverSupport GX pX ι μ)
  let twoCovY : (Fin 4 ↪ Fin 8) → PerfMatch 4 → Bool :=
    fun ι μ => decide (HasTwoCoverSupport GY pY ι μ)
  -- Relate `supX`, `supY` back to `sideSingletonSupportGraph` / `otherSideSingletonSupportGraph` via `σ`!
  have hsupY_eq : supY = (otherSideSingletonSupportGraph G X hBY.1 eCut).image (Sym2.map σ) := by
    ext e
    simp only [supY, otherSideSingletonSupportGraph, mem_filter, mem_image, allPairs8, mem_univ, true_and]
    constructor
    · rintro ⟨hnd, a, b, rfl, hS⟩
      refine ⟨s(σ.symm a, σ.symm b), ⟨?_, σ.symm a, σ.symm b, rfl, ?_⟩, by simp⟩
      · rw [Sym2.mk_isDiag_iff] at hnd ⊢; exact fun h => hnd (σ.symm.injective h)
      · rcases hS with ⟨hab, S, ι₂, ι₆, μ₆, h0, h1, hdisj, hP1, hP3⟩
        refine ⟨fun h => hab (σ.symm.injective h), S, ι₂.trans σ.symm.toEmbedding,
          ι₆.trans σ.symm.toEmbedding, μ₆, by simp [h0], by simp [h1],
          fun i j h => hdisj i j (σ.symm.injective h), hP1, hP3⟩
    · rintro ⟨e0, ⟨hnd0, a0, b0, rfl, hS0⟩, rfl⟩
      refine ⟨?_, σ a0, σ b0, rfl, ?_⟩
      · change ¬ (s(σ a0, σ b0)).IsDiag; rw [Sym2.mk_isDiag_iff]; rw [Sym2.mk_isDiag_iff] at hnd0
        exact fun h => hnd0 (σ.injective h)
      · rcases hS0 with ⟨hab, S, ι₂, ι₆, μ₆, h0, h1, hdisj, hP1, hP3⟩
        have hc1 : pY ∘ (ι₂.trans σ.toEmbedding) = pY0 ∘ ι₂ := by funext k; simp [pY]
        have hc3 : pY ∘ (ι₆.trans σ.toEmbedding) = pY0 ∘ ι₆ := by funext k; simp [pY]
        refine ⟨fun h => hab (σ.injective h), S, ι₂.trans σ.toEmbedding,
          ι₆.trans σ.toEmbedding, μ₆, by simp [h0], by simp [h1],
          fun i j h => hdisj i j (σ.injective h), ?_, ?_⟩
        · rw [hc1]; exact hP1
        · rw [hc3]; exact hP3
  have hsupX_eq : supX = (sideSingletonSupportGraph G X hBX.1 eCut).image (Sym2.map σ) := by
    ext e
    simp only [supX, sideSingletonSupportGraph, mem_filter, mem_image, allPairs8, mem_univ, true_and]
    constructor
    · rintro ⟨hnd, a, b, rfl, hS⟩
      refine ⟨s(σ.symm a, σ.symm b), ⟨?_, σ.symm a, σ.symm b, rfl, ?_⟩, by simp⟩
      · rw [Sym2.mk_isDiag_iff] at hnd ⊢; exact fun h => hnd (σ.symm.injective h)
      · rcases hS with ⟨hab, S, ι₂, ι₆, μ₆, h0, h1, hdisj, hP1, hP3⟩
        refine ⟨fun h => hab (σ.symm.injective h), S, ι₂.trans σ.symm.toEmbedding,
          ι₆.trans σ.symm.toEmbedding, μ₆, by simp [h0], by simp [h1],
          fun i j h => hdisj i j (σ.symm.injective h), hP1, hP3⟩
    · rintro ⟨e0, ⟨hnd0, a0, b0, rfl, hS0⟩, rfl⟩
      refine ⟨?_, σ a0, σ b0, rfl, ?_⟩
      · change ¬ (s(σ a0, σ b0)).IsDiag; rw [Sym2.mk_isDiag_iff]; rw [Sym2.mk_isDiag_iff] at hnd0
        exact fun h => hnd0 (σ.injective h)
      · rcases hS0 with ⟨hab, S, ι₂, ι₆, μ₆, h0, h1, hdisj, hP1, hP3⟩
        have hc1 : pX ∘ (ι₂.trans σ.toEmbedding) = pX0 ∘ ι₂ := by funext k; simp [pX]
        have hc3 : pX ∘ (ι₆.trans σ.toEmbedding) = pX0 ∘ ι₆ := by funext k; simp [pX]
        refine ⟨fun h => hab (σ.injective h), S, ι₂.trans σ.toEmbedding,
          ι₆.trans σ.toEmbedding, μ₆, by simp [h0], by simp [h1],
          fun i j h => hdisj i j (σ.injective h), ?_, ?_⟩
        · rw [hc1]; exact hP1
        · rw [hc3]; exact hP3
  let m : EightCutParityData := {
    xX := sideParity8 GX pX
    xY := sideParity8 GY pY
    sX := extSingletonParity GX pX
    sY := extSingletonParity GY pY
    yX := extTwoTwoParity GX pX
    yY := extTwoTwoParity GY pY
    supX := supX
    supY := supY
    twoCovX := twoCovX
    twoCovY := twoCovY
    hxX_ref := hxX_ref
    hxX_filt := hxX_filt
    hxY_ref := hxY_ref
    hxY_filt := hxY_filt
    hpairing := hpairing
    hsplitX_pair := fun M => extSplit_pair_law GX hcardX3 pX hGX_deg M
    hsplitY_pair := fun M => extSplit_pair_law GY hcardY3 pY hGY_deg M
    hsplitX_sum := fun M => extSplit_sum_s_law GX hcardX3 pX hGX_deg M
    hsplitY_sum := fun M => extSplit_sum_s_law GY hcardY3 pY hGY_deg M
    hyX_comm := fun M e₁ e₂ => extTwoTwo_comm GX pX M e₁ e₂
    hyY_comm := fun M e₁ e₂ => extTwoTwo_comm GY pY M e₁ e₂
    hyX_compl := fun M => extTwoTwo_compl GX pX M
    hyY_compl := fun M => extTwoTwo_compl GY pY M
    hsX_imp := fun M e hs => by
      unfold extSingletonParity at hs
      split_ifs at hs with h
      · have hodd := of_decide_eq_true hs
        have hne := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hodd; exact Nat.not_odd_zero hodd)
        rcases mem_image.mp h.2 with ⟨a, _, ha⟩
        refine mem_filter.mpr ⟨perfMatch8_pairs_subset_allPairs8 M h.2, a, M.mate a, ha.symm,
          singletonSplit_nonempty_implies_support GX pX M h.1 ⟨e, h.2⟩ hne ha.symm⟩
    hsY_imp := fun M e hs => by
      unfold extSingletonParity at hs
      split_ifs at hs with h
      · have hodd := of_decide_eq_true hs
        have hne := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hodd; exact Nat.not_odd_zero hodd)
        rcases mem_image.mp h.2 with ⟨a, _, ha⟩
        refine mem_filter.mpr ⟨perfMatch8_pairs_subset_allPairs8 M h.2, a, M.mate a, ha.symm,
          singletonSplit_nonempty_implies_support GY pY M h.1 ⟨e, h.2⟩ hne ha.symm⟩
    hyX_imp := fun M e₁ e₂ ι M_L hy hιm hιp => by
      unfold extTwoTwoParity at hy
      split_ifs at hy with h
      · have hodd := of_decide_eq_true hy
        have hne := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hodd; exact Nat.not_odd_zero hodd)
        obtain ⟨μ, hμne, hsup⟩ := twoTwoSplit_nonempty_implies_twoCover GX pX M h.1
          (fun hEq => h.2.2.2 (congrArg Subtype.val hEq)) hne ι M_L hιm hιp
        exact ⟨μ, hμne, decide_eq_true hsup⟩
    hyY_imp := fun M e₁ e₂ ι M_L hy hιm hιp => by
      unfold extTwoTwoParity at hy
      split_ifs at hy with h
      · have hodd := of_decide_eq_true hy
        have hne := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hodd; exact Nat.not_odd_zero hodd)
        obtain ⟨μ, hμne, hsup⟩ := twoTwoSplit_nonempty_implies_twoCover GY pY M h.1
          (fun hEq => h.2.2.2 (congrArg Subtype.val hEq)) hne ι M_L hιm hιp
        exact ⟨μ, hμne, decide_eq_true hsup⟩
    hsup_disj := by
      rw [hsupX_eq, hsupY_eq, Finset.disjoint_left]
      intro e hX hY
      rcases mem_image.mp hX with ⟨e1, he1, rfl⟩
      rcases mem_image.mp hY with ⟨e2, he2, hEq⟩
      have h12 : e2 = e1 := Sym2.map.injective σ.injective hEq
      subst h12
      exact Finset.disjoint_left.mp
        (eightCut_complement_implies_other_side G X hBX.1 hBY.1 eCut hno2).1 he1 he2
    htwoCov_excl := fun ι μX μY hne hX2 => by
      dsimp only [twoCovX, twoCovY] at hX2 ⊢
      rw [decide_eq_false_iff_not]
      intro hY2
      have hX2' : HasTwoCoverSupport GX pX ι μX := of_decide_eq_true hX2
      let ι0 : Fin 4 ↪ Fin 8 := ι.trans σ.symm.toEmbedding
      have hX0 : HasTwoCoverSupport GX pX0 ι0 μX := hX2'
      have hY0 : HasTwoCoverSupport GY pY0 ι0 μY := hY2
      obtain ⟨H, hH, h4⟩ := eightCut_fourCrossing_splice G X hBX.1 hBY.1 eCut ι0 hne hX0 hY0
      exact hno4 H hH h4
  }
  refine ⟨m, pX, R_X, hRX_cov, hRXc_ham, ?_, ?_, ?_, rfl, pY, rfl, fun _ _ hs => decide_eq_true hs⟩
  · intro a b hs
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun hd =>
      hs.1 (Sym2.mk_isDiag_iff.mp hd)⟩, a, b, rfl, hs⟩
  · intro ι μ hs
    exact decide_eq_true hs
  · intro hY_no_pm
    change ¬ HasPerfMatch8 supY
    intro ⟨M, hM⟩
    apply hY_no_pm
    refine ⟨M.permute σ.symm, ?_⟩
    intro e he
    rcases mem_image.mp he with ⟨i, _, rfl⟩
    have hm : s(σ i, M.mate (σ i)) ∈ supY := hM (mem_image_of_mem _ (mem_univ (σ i)))
    rw [hsupY_eq] at hm
    rcases mem_image.mp hm with ⟨e0, he0, hEq⟩
    have hEq' : e0 = s(i, (M.permute σ.symm).mate i) := by
      apply Sym2.map.injective σ.injective
      rw [hEq]; simp [PerfMatch.permute]
    exact hEq' ▸ he0

/-- Extract the parity data and the actual left shore in canonical port order.
The last implication transports the optional matching restriction on the right.
Keeping it separate lets short shores use the same reduction without assuming it. -/
theorem eightCut_to_parity_data (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    (R B_X B_Y : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R)
    (hBX : IsCycleOn G X B_X) (hBY : IsCycleOn G Xᶜ B_Y)
    (hdisjX : Disjoint R B_X) (hdisjY : Disjoint R B_Y)
    (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X})
    (hnoAll8 : ∀ R' : Finset (Sym2 V), IsHamiltonCycleEdges G R' →
      R' ∩ cutEdges G X = cutEdges G X → R' = R)
    (hno2 : ∀ H : Finset (Sym2 V), IsHamiltonCycleEdges G H → (H ∩ cutEdges G X).card ≠ 2)
    (hno4 : ∀ H : Finset (Sym2 V), IsHamiltonCycleEdges G H → (H ∩ cutEdges G X).card ≠ 4) :
    let GX := sideMultigraph G X (internalEdges G X) (Subset.refl _)
      ⟨Classical.choose hBX.1, Classical.choose_spec hBX.1⟩
    ∃ (m : EightCutParityData) (p : Fin 8 → {v : V // v ∈ X}) (S : Finset {e // e ∈ internalEdges G X}),
      GX.IsPathCover (m := 4) p P_canon8 S ∧ GX.IsHamiltonCycle Sᶜ ∧
      (∀ a b, HasSingletonSupport GX p a b → s(a, b) ∈ m.supX) ∧
      (∀ ι μ, HasTwoCoverSupport GX p ι μ → m.twoCovX ι μ = true) ∧
      (¬ HasPerfMatch8 (otherSideSingletonSupportGraph G X hBY.1 eCut) → ¬ HasPerfMatch8 m.supY) := by
  obtain ⟨m, p, S, ha, hb, hc, hd, he, _⟩ :=
    eightCut_to_realized_data G hreg R B_X B_Y X hR hBX hBY hdisjX hdisjY eCut hnoAll8 hno2 hno4
  exact ⟨m, p, S, ha, hb, hc, hd, he⟩

/-- Specialize the common reduction to a matching obstruction on the right. -/
private lemma eightCut_parity_model_from_sideY (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    (R B_X B_Y : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R)
    (hBX : IsCycleOn G X B_X) (hBY : IsCycleOn G Xᶜ B_Y)
    (hdisjX : Disjoint R B_X) (hdisjY : Disjoint R B_Y)
    (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X})
    (hnoAll8 : ∀ R' : Finset (Sym2 V), IsHamiltonCycleEdges G R' →
      R' ∩ cutEdges G X = cutEdges G X → R' = R)
    (hno2 : ∀ H : Finset (Sym2 V), IsHamiltonCycleEdges G H → (H ∩ cutEdges G X).card ≠ 2)
    (hno4 : ∀ H : Finset (Sym2 V), IsHamiltonCycleEdges G H → (H ∩ cutEdges G X).card ≠ 4)
    (hY_no_pm : ¬ HasPerfMatch8 (otherSideSingletonSupportGraph G X hBY.1 eCut)) :
    Nonempty EightCutParityModel := by
  obtain ⟨m, _, _, _, _, _, _, h⟩ := eightCut_to_parity_data G hreg R B_X B_Y X
    hR hBX hBY hdisjX hdisjY eCut hnoAll8 hno2 hno4
  exact ⟨⟨m, h hY_no_pm⟩⟩

/-- **Unconditional Eight-Cut Graph-to-Parity Reduction**:
Let `G` be a finite simple 4-regular graph with Hamilton cycle `R` whose complement decomposes into
two disjoint cycles `B_X` on `X` and `B_Y` on `Xᶜ` joined by 8 cut edges `eCut`.
If `G` has NO second all-8 Hamilton cycle, NO 2-crossing Hamilton cycle, and NO 4-crossing Hamilton
cycle, AND at least one of the four graphs `SupX`, `SupY`, `allPairs8 \ SupX`, `allPairs8 \ SupY`
has no perfect matching, then there exists a witness of `EightCutParityModel`. -/
theorem eightCut_to_parity_model (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    (R B_X B_Y : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R)
    (hBX : IsCycleOn G X B_X) (hBY : IsCycleOn G Xᶜ B_Y)
    (hdisjX : Disjoint R B_X) (hdisjY : Disjoint R B_Y)
    (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X})
    (hnoAll8 : ∀ R' : Finset (Sym2 V), IsHamiltonCycleEdges G R' →
      R' ∩ cutEdges G X = cutEdges G X → R' = R)
    (hno2 : ∀ H : Finset (Sym2 V), IsHamiltonCycleEdges G H → (H ∩ cutEdges G X).card ≠ 2)
    (hno4 : ∀ H : Finset (Sym2 V), IsHamiltonCycleEdges G H → (H ∩ cutEdges G X).card ≠ 4)
    (hnoPM :
      ¬ HasPerfMatch8 (sideSingletonSupportGraph G X hBX.1 eCut) ∨
      ¬ HasPerfMatch8 (otherSideSingletonSupportGraph G X hBY.1 eCut) ∨
      ¬ HasPerfMatch8 (allPairs8 \ sideSingletonSupportGraph G X hBX.1 eCut) ∨
      ¬ HasPerfMatch8 (allPairs8 \ otherSideSingletonSupportGraph G X hBY.1 eCut)) :
    Nonempty EightCutParityModel := by
  have hcomp := eightCut_complement_implies_other_side G X hBX.1 hBY.1 eCut hno2
  have hside : ¬ HasPerfMatch8 (sideSingletonSupportGraph G X hBX.1 eCut) ∨
      ¬ HasPerfMatch8 (otherSideSingletonSupportGraph G X hBY.1 eCut) := by
    rcases hnoPM with hX | hY | hcX | hcY
    · exact Or.inl hX
    · exact Or.inr hY
    · exact Or.inr (hcomp.2.1 hcX)
    · exact Or.inl (hcomp.2.2 hcY)
  rcases hside with hX_no | hY_no
  · -- Swap `X` and `Xᶜ`!
    have hcut_symm : cutEdges G Xᶜ = cutEdges G X := by
      ext e; simp only [cutEdges, mem_filter, compl_compl]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
    let eCut' : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G Xᶜ} :=
      eCut.trans (Equiv.subtypeEquivRight fun e => by rw [hcut_symm])
    have hBY' : IsCycleOn G Xᶜᶜ B_X := by rwa [compl_compl]
    have hX_no' : ¬ HasPerfMatch8 (otherSideSingletonSupportGraph G Xᶜ hBY'.1 eCut') := by
      intro ⟨M, hM⟩
      apply hX_no; refine ⟨M, ?_⟩
      intro e he
      have hm := hM he
      simp only [otherSideSingletonSupportGraph, sideSingletonSupportGraph, mem_filter] at hm ⊢
      rcases hm with ⟨hnd, a, b, rfl, hS⟩
      refine ⟨hnd, a, b, rfl, ?_⟩
      -- Identify `(sideMultigraph G Xᶜᶜ ..., cutPortOut G Xᶜ eCut')` with `(sideMultigraph G X ..., cutPortIn G X eCut)`!
      let vX : {v : V // v ∈ X} := ⟨Classical.choose hBX.1, Classical.choose_spec hBX.1⟩
      let vX' : {v : V // v ∈ Xᶜᶜ} := ⟨Classical.choose hBY'.1, Classical.choose_spec hBY'.1⟩
      have hp_eq' : ∀ k : Fin 8, (cutPortOut G Xᶜ eCut' k).1 = (cutPortIn G X eCut k).1 := by
        intro k
        have h1 : (eCut k).1 = s((cutPortIn G X eCut k).1, (cutPortOut G X eCut k).1) := cutPort_eq G X eCut k
        have h2 : (eCut' k).1 = s((cutPortIn G Xᶜ eCut' k).1, (cutPortOut G Xᶜ eCut' k).1) := cutPort_eq G Xᶜ eCut' k
        have h12 : (eCut' k).1 = (eCut k).1 := rfl
        rw [h12, h1] at h2
        rcases Sym2.eq_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exfalso; exact (mem_compl.mp (cutPortIn G Xᶜ eCut' k).2) (ha ▸ (cutPortIn G X eCut k).2)
        · exact ha.symm
      -- Transport `HasSingletonSupport` along the canonical vertex/edge equivalences `Xᶜᶜ ≃ X`!
      let eV : {v : V // v ∈ Xᶜᶜ} ≃ {v : V // v ∈ X} :=
        Equiv.subtypeEquivRight fun v => by simp
      have hIX_eq : internalEdges G Xᶜᶜ = internalEdges G X := by simp
      let eE : {e : Sym2 V // e ∈ internalEdges G Xᶜᶜ} ≃ {e : Sym2 V // e ∈ internalEdges G X} :=
        Equiv.subtypeEquivRight fun e => by rw [hIX_eq]
      let GX := sideMultigraph G X (internalEdges G X) (Subset.refl _) vX
      let GX' := sideMultigraph G Xᶜᶜ (internalEdges G Xᶜᶜ) (Subset.refl _) vX'
      have hends : ∀ x : {e : Sym2 V // e ∈ internalEdges G Xᶜᶜ},
          GX.ends (eE x) = (GX'.ends x).map eV := by
        intro x
        have heG : x.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp x.2).1
        rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨x.1, heG⟩ with ⟨u, w, _, huw⟩
        change x.1 = s(u, w) at huw
        have hx2 : x.1 ∈ internalEdges G X := hIX_eq ▸ x.2
        have huX : u ∈ X := (mem_filter.mp hx2).2 u (by simp [huw])
        have hwX : w ∈ X := (mem_filter.mp hx2).2 w (by simp [huw])
        have huX' : u ∈ Xᶜᶜ := by simpa using huX
        have hwX' : w ∈ Xᶜᶜ := by simpa using hwX
        change (x.1).map _ = ((x.1).map _).map eV
        rw [huw]
        change s(if h : u ∈ X then ⟨u, h⟩ else vX, if h : w ∈ X then ⟨w, h⟩ else vX) =
          s(eV (if h : u ∈ Xᶜᶜ then ⟨u, h⟩ else vX'), eV (if h : w ∈ Xᶜᶜ then ⟨w, h⟩ else vX'))
        simp only [huX, hwX, huX', hwX', ↓reduceDIte]; rfl
      have hport : ∀ k : Fin 8, eV (cutPortOut G Xᶜ eCut' k) = cutPortIn G X eCut k := fun k =>
        Subtype.ext (hp_eq' k)
      have hcov_trans : ∀ {m : ℕ} (ι : Fin (2 * m) ↪ Fin 8) (μ : PerfMatch (2 * m))
          (S : Finset {e : Sym2 V // e ∈ internalEdges G Xᶜᶜ}),
          GX'.IsPathCover (m := m) (cutPortOut G Xᶜ eCut' ∘ ι) μ S →
          GX.IsPathCover (m := m) (cutPortIn G X eCut ∘ ι) μ (S.map eE.toEmbedding) := by
        intro m ι μ S hP
        have hadj : ∀ {u w : {v : V // v ∈ Xᶜᶜ}},
            (GX'.toSimpleGraph S).Reachable u w →
            (GX.toSimpleGraph (S.map eE.toEmbedding)).Reachable (eV u) (eV w) := by
          intro u w ⟨q⟩
          induction q with
          | nil => exact .refl _
          | @cons x y z hxy _ ih =>
            obtain ⟨e₀, he₀S, he₀end⟩ := (GX'.adj_toSimpleGraph_iff S x y).mp hxy
            have hstep : (GX.toSimpleGraph (S.map eE.toEmbedding)).Reachable (eV x) (eV y) :=
              SimpleGraph.Adj.reachable ⟨eE e₀, mem_map.mpr ⟨e₀, he₀S, rfl⟩,
                by rw [hends e₀, he₀end]; rfl⟩
            exact hstep.trans ih
        refine ⟨fun v => ?_, fun k => ?_, fun v => ?_⟩
        · have hdeg : GX.deg (S.map eE.toEmbedding) v = GX'.deg S (eV.symm v) := by
            unfold Multigraph.deg Multigraph.incEdges
            refine Finset.card_bij (fun e _ => eE.symm e) ?_ ?_ ?_
            · intro e he
              rcases mem_filter.mp he with ⟨hm, hv⟩
              rcases mem_map.mp hm with ⟨e₀, he₀S, rfl⟩
              refine mem_filter.mpr ⟨by simpa using he₀S, ?_⟩
              have hv' : v ∈ (GX'.ends e₀).map eV := by rwa [← hends e₀]
              rcases Sym2.mem_map.mp hv' with ⟨u, hu, rfl⟩
              simpa using hu
            · intro a _ b _ h; exact eE.symm.injective h
            · intro e₀ he₀
              rcases mem_filter.mp he₀ with ⟨he₀S, hv⟩
              refine ⟨eE e₀, mem_filter.mpr ⟨mem_map.mpr ⟨e₀, he₀S, rfl⟩, ?_⟩, by simp⟩
              rw [hends e₀]
              exact Sym2.mem_map.mpr ⟨eV.symm v, hv, by simp⟩
          have hpm : Multigraph.portMult (cutPortIn G X eCut ∘ ι) v =
              Multigraph.portMult (cutPortOut G Xᶜ eCut' ∘ ι) (eV.symm v) := by
            unfold Multigraph.portMult
            congr 1; ext k; simp only [mem_filter, mem_univ, true_and, Function.comp]
            rw [← hport (ι k)]; exact ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
          rw [hdeg, hpm]; exact hP.1 (eV.symm v)
        · have := hadj (hP.2.1 k)
          simpa [Function.comp, hport] using this
        · obtain ⟨k, hk⟩ := hP.2.2 (eV.symm v)
          exact ⟨k, by simpa [Function.comp, hport] using hadj hk⟩
      rcases hS with ⟨hab, S, ι₂, ι₆, μ₆, h0, h1, hdisj, hP1, hP3⟩
      have hmap_compl : (S.map eE.toEmbedding)ᶜ = Sᶜ.map eE.toEmbedding := by
        ext e; simp only [mem_compl, mem_map, Equiv.toEmbedding_apply]
        constructor
        · intro h; exact ⟨eE.symm e, fun hm => h ⟨eE.symm e, hm, by simp⟩, by simp⟩
        · rintro ⟨e₀, he₀, rfl⟩ ⟨e₁, he₁, hEq⟩; exact he₀ (eE.injective hEq ▸ he₁)
      have hP1' := hcov_trans (m := 1) ι₂ perfMatch2 S hP1
      have hP3' := hcov_trans (m := 3) ι₆ μ₆ Sᶜ hP3
      rw [← hmap_compl] at hP3'
      exact ⟨hab, S.map eE.toEmbedding, ι₂, ι₆, μ₆, h0, h1, hdisj, hP1', hP3'⟩
    exact eightCut_parity_model_from_sideY G hreg R B_Y B_X Xᶜ hR hBY hBY' hdisjY hdisjX eCut'
      (fun R' hR' hc => hnoAll8 R' hR' (by rwa [hcut_symm] at hc))
      (fun H hH => by rw [hcut_symm]; exact hno2 H hH)
      (fun H hH => by rw [hcut_symm]; exact hno4 H hH)
      hX_no'
  · exact eightCut_parity_model_from_sideY G hreg R B_X B_Y X hR hBX hBY hdisjX hdisjY eCut
      hnoAll8 hno2 hno4 hY_no

/-- **Conditional Eight-Cut Support & Complement-Support Bridge Theorem**:
Given the finite parity-incompatibility certificate `hunsat : IsEmpty EightCutParityModel`
(proved in `EightCutCert.Unsat`), let `G` be a finite simple 4-regular graph with a Hamilton cycle `R` whose
complement decomposes into two cycles `B_X` on `X` and `B_Y` on `Xᶜ` joined by 8 cut edges `eCut`.
If either singleton support graph or its complement on `Fin 8` lacks a perfect matching, then `G`
possesses a second Hamilton cycle `H ≠ R` crossing `cutEdges G X` in 2, 4, or 8 edges! -/
theorem eightCut_support_second_hamilton_of_unsat
    (hunsat : IsEmpty EightCutParityModel)
    (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    (R B_X B_Y : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R)
    (hBX : IsCycleOn G X B_X) (hBY : IsCycleOn G Xᶜ B_Y)
    (hdisjX : Disjoint R B_X) (hdisjY : Disjoint R B_Y)
    (eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X})
    (hnoPM :
      ¬ HasPerfMatch8 (sideSingletonSupportGraph G X hBX.1 eCut) ∨
      ¬ HasPerfMatch8 (otherSideSingletonSupportGraph G X hBY.1 eCut) ∨
      ¬ HasPerfMatch8 (allPairs8 \ sideSingletonSupportGraph G X hBX.1 eCut) ∨
      ¬ HasPerfMatch8 (allPairs8 \ otherSideSingletonSupportGraph G X hBY.1 eCut)) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ R ∧
      ((H ∩ cutEdges G X).card = 2 ∨ (H ∩ cutEdges G X).card = 4 ∨
        H ∩ cutEdges G X = cutEdges G X) := by
  obtain ⟨_, hcut_subR, _, _, _, _⟩ := twoCycle_decomp_edges G hreg hR hBX hBY hdisjX hdisjY
  have hcut8 : (cutEdges G X).card = 8 := by
    rw [← Fintype.card_coe]; exact (Fintype.card_congr eCut).symm.trans (Fintype.card_fin 8)
  have hR8 : (R ∩ cutEdges G X).card = 8 := by
    rw [Finset.inter_eq_right.mpr hcut_subR, hcut8]
  by_contra hnone
  push Not at hnone
  have hnoAll8 : ∀ R' : Finset (Sym2 V), IsHamiltonCycleEdges G R' →
      R' ∩ cutEdges G X = cutEdges G X → R' = R := fun R' hR' h8 => by
    by_contra hne
    exact (hnone R' hR' hne).2.2 h8
  have hno2 : ∀ H : Finset (Sym2 V), IsHamiltonCycleEdges G H → (H ∩ cutEdges G X).card ≠ 2 :=
    fun H hH h2 => by
      have hne : H ≠ R := fun hEq => by subst hEq; omega
      exact (hnone H hH hne).1 h2
  have hno4 : ∀ H : Finset (Sym2 V), IsHamiltonCycleEdges G H → (H ∩ cutEdges G X).card ≠ 4 :=
    fun H hH h4 => by
      have hne : H ≠ R := fun hEq => by subst hEq; omega
      exact (hnone H hH hne).2.1 h4
  obtain ⟨m⟩ := eightCut_to_parity_model G hreg R B_X B_Y X hR hBX hBY hdisjX hdisjY eCut
    hnoAll8 hno2 hno4 hnoPM
  exact hunsat.false m

end GlobalEightCut

end EightCutParity

end Sheehan
