import MathProofs.ErdosGyarfas.DiameterFour.Statements
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Basic
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Doubling
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Connectivity
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Conjectures
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.SmallOrders
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Orders17
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Orders26
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Orders33
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Orders38
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.DegreeBounds
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.BoundedSearch

/-!
# Ducoffe–Dumitru structural theory, small orders and SMS coverage (PR #140)

Umbrella module assembling the complete formalization of Sections 2–4 of Ducoffe–Dumitru,
*Towards a more structured search for Erdős–Gyárfás counter-examples*, arXiv:2609.28594v1,
together with the proof through order 38 and the Section 5 reduction.

* **Section 2 (`Connectivity.lean`):** Lemma 2.1 (`edge_in_dyadic_plus_one_cycle`),
  Corollary 2.2 (`connected`, `not_isBridge`, `isEdgeConnected_two`),
  Theorem 2.3 (`cut_vertex_structure`), Corollary 2.4 (`biconnected_of_even`);
* **Section 3 (`Basic.lean`, `Doubling.lean`):** Lemma 3.1 (`edges_le_of_two_degenerate`),
  Lemma 3.2 (all five Royle reductions), Theorem 3.3 (`edges_le_two_mul_sub_two`),
  Proposition 3.4 (`two_mul_card_le_three_mul_low`), Lemma 3.5 (doubling graph `M` on `H`,
  `|L₂| ≤ 2h - 3` for `h ≥ 2`, plus the `h = 4` sharpening `|L₂| ≤ 4`),
  Corollary 3.6 (`lowVerts_ne_lowVertsOf_two`), Theorem 3.7 (`3h + 3 ≤ n`),
  Theorem 3.8 (`no_dyadic_subdivision`);
* **Section 4 (`Conjectures.lean`):** Theorem 4.2 (`conjecture41_iff_erdosGyarfas`),
  Theorem 4.4 (`conjecture43_iff_bipartite_erdosGyarfas`);
* **Small orders (`SmallOrders.lean`, `Royle15.lean`):** pure analytical `C₄` proof for `n ≤ 9`
  (`hasCycleOfLength_four_of_le_9`), and full unconditional Royle theorem `n ≤ 15`
  (`hasDyadicCycle_of_le_15`, `IsMinCounterexample.sixteen_le_card`);
* **Orders 16 and 17** (`Orders17.lean`) use `Cert16` to include 16-cycles.
* **Section 5** (`Section5.lean`) proves the reduction to semantic SMS zero-counts.
* **Orders through 38** (`Orders38.lean`) follow from maximum-degree exclusions
  and a split by triangle type and shortest cycle. `Symmetric.Girth` proves
  coverage using relabelling and isolated padding. The previous degree and
  single-hub roots follow by restriction to the support.
* **The remaining orders of Theorem 5.1(1)** are 39 and 40. At both orders a minimal
  counterexample would have maximum degree at most nine. `DucoffeDumitruMin lo hi`
  excludes such minimal counterexamples on `Fin n` for `lo < n ≤ hi`, with no
  degree restriction. `ducoffeDumitruOrder40_of_min38` requires only
  `DucoffeDumitruMin 38 40`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset DucoffeDumitru

universe u

/-- **Exact minimal-counterexample residual on `(lo, hi]`.** No lexicographically minimal
Erdős–Gyárfás counterexample exists on `Fin n` for `lo < n ≤ hi`. -/
def DucoffeDumitruMin (lo hi : ℕ) : Prop :=
  ∀ (n : ℕ), lo < n → n ≤ hi →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ¬IsMinCounterexample G

theorem ducoffeDumitruMin_mono {lo hi₁ hi₂ : ℕ} (hle : hi₁ ≤ hi₂)
    (h : DucoffeDumitruMin lo hi₂) : DucoffeDumitruMin lo hi₁ :=
  fun n hlo hhi G _ => h n hlo (le_trans hhi hle) G

namespace DucoffeDumitru

/-- **Structurally reduced minimal counterexample.** Packages a minimal counterexample together
with all structural constraints proved in `Basic.lean`, `Doubling.lean`, `Connectivity.lean`,
`SmallOrders.lean`, and `Royle15.lean`. -/
structure IsReducedMinCounterexample {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop where
  min : IsMinCounterexample G
  sixteen_le_card : 16 ≤ Fintype.card V
  edgeConnected_two : G.IsEdgeConnected 2
  biconnected_of_even : Even (Fintype.card V) → IsBiconnected G
  no_high_high_adj : ∀ u ∈ highVerts G, ∀ v ∈ highVerts G, ¬G.Adj u v
  exists_low_adj_of_low : ∀ v ∈ lowVerts G, ∃ u ∈ lowVerts G, G.Adj v u
  edges_le : #G.edgeFinset ≤ 2 * Fintype.card V - 2
  three_mul_high_add_three_le : 3 * #(highVerts G) + 3 ≤ Fintype.card V
  card_lowVertsOf_two_le : 2 ≤ #(highVerts G) → #(lowVertsOf G 2) ≤ 2 * #(highVerts G) - 3
  card_lowVertsOf_two_le_four : #(highVerts G) = 4 → #(lowVertsOf G 2) ≤ 4
  edge_in_dyadic_plus_one_cycle : ∀ u v : V, G.Adj u v →
    ∃ (k : ℕ) (c : G.Walk u u), 1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(u, v) ∈ c.edges
  one_add_two_mul_degree_le : ∀ u : V, 1 + 2 * G.degree u ≤ Fintype.card V
  two_add_two_mul_degree_le_of_odd : ∀ u : V, Odd (G.degree u) → 2 + 2 * G.degree u ≤ Fintype.card V

/-- Every minimal counterexample automatically satisfies all proved Sections 2–3 and `n ≤ 15`
structural constraints. -/
theorem IsMinCounterexample.isReduced {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G) : IsReducedMinCounterexample G where
  min := hG
  sixteen_le_card := hG.sixteen_le_card
  edgeConnected_two := hG.isEdgeConnected_two
  biconnected_of_even := hG.biconnected_of_even
  no_high_high_adj _ hu _ hv := hG.no_high_high_adj hu hv
  exists_low_adj_of_low _ hv := hG.exists_low_adj_of_low hv
  edges_le := hG.edges_le_two_mul_sub_two
  three_mul_high_add_three_le := hG.three_mul_high_add_three_le
  card_lowVertsOf_two_le hh := hG.card_lowVertsOf_two_le hh
  card_lowVertsOf_two_le_four hh := hG.card_lowVertsOf_two_le_four_of_high_eq_four hh
  edge_in_dyadic_plus_one_cycle _ _ huv := hG.edge_in_dyadic_plus_one_cycle huv
  one_add_two_mul_degree_le u :=
    one_add_two_mul_degree_le hG.min_deg (fun h => hG.no_dyadic h.hasDyadicCycle_of_four) u
  two_add_two_mul_degree_le_of_odd _ hodd :=
    two_add_two_mul_degree_le_of_odd hG.min_deg
      (fun h => hG.no_dyadic h.hasDyadicCycle_of_four) hodd

/-- Given no minimal counterexample of order `16 ≤ n ≤ hi`, every nonempty finite simple graph of
order `≤ hi` and minimum degree at least three contains a dyadic cycle. -/
theorem hasDyadicCycle_of_ddMin {hi : ℕ} (hDD : DucoffeDumitruMin 15 hi)
    {V : Type u} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v) (hle : Fintype.card V ≤ hi) : HasDyadicCycle G := by
  by_contra hno
  obtain ⟨k, H, _, hk_le, hH⟩ := exists_min_counterexample ⟨‹Nonempty V›, hmin, hno⟩
  have h16 := hH.sixteen_le_card
  rw [Fintype.card_fin] at h16
  exact hDD k (by omega) (le_trans hk_le hle) H hH

/-- **Reduction of `DucoffeDumitruOrder40` to `16 ≤ n ≤ 40` minimal counterexamples.** -/
theorem ducoffeDumitruOrder40_of_min15 (hDD : DucoffeDumitruMin 15 40) :
    DucoffeDumitruOrder40 :=
  fun _ _ _ _ _ hmin hle => hasDyadicCycle_of_ddMin hDD hmin hle

/-- **Reduction of `DucoffeDumitruOrder40` to structurally reduced minimal counterexamples on
`16 ≤ n ≤ 40`.** -/
theorem ducoffeDumitruOrder40_of_reduced
    (hRed : ∀ n, 15 < n → n ≤ 40 →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ¬IsReducedMinCounterexample G) :
    DucoffeDumitruOrder40 :=
  ducoffeDumitruOrder40_of_min15 fun n h15 h40 G _ hG => hRed n h15 h40 G hG.isReduced

/-! ### Orders through 17 and Section 5 coverage (tranche 10r) -/

/-- No minimal counterexample has order `≤ 17` (see `Orders17.lean`). -/
theorem not_isMinCounterexample_of_le_17 {n : ℕ} (hn : n ≤ 17) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ¬IsMinCounterexample G := fun hG => by
  have h18 := hG.eighteen_le_card
  rw [Fintype.card_fin] at h18
  omega

/-- **`16 ≤ n ≤ 17` discharged unconditionally:** `DucoffeDumitruMin 15 17` holds. -/
theorem ducoffeDumitruMin_15_17 : DucoffeDumitruMin 15 17 :=
  fun _ _ hn G _ => not_isMinCounterexample_of_le_17 hn G

/-- **Residual lower end raised from `15` to `17`.** For every `hi`, the exact residual
`DucoffeDumitruMin 17 hi` (orders `18 ≤ n ≤ hi`) implies `DucoffeDumitruMin 15 hi`. -/
theorem ducoffeDumitruMin_15_of_17 {hi : ℕ} (h : DucoffeDumitruMin 17 hi) :
    DucoffeDumitruMin 15 hi := fun n _ hhi G _ => by
  by_cases h17 : 17 < n
  · exact h n h17 hhi G
  · exact not_isMinCounterexample_of_le_17 (by omega) G

/-- **Reduction of `DucoffeDumitruOrder40` to `18 ≤ n ≤ 40` minimal counterexamples.** -/
theorem ducoffeDumitruOrder40_of_min17 (hDD : DucoffeDumitruMin 17 40) :
    DucoffeDumitruOrder40 :=
  ducoffeDumitruOrder40_of_min15 (ducoffeDumitruMin_15_of_17 hDD)

/-- **Ducoffe–Dumitru Theorem 5.1(1), Section 5.3 argument, with the `n ≤ 17` input proved.**
The only hypotheses are the Table 1 search outcomes, stated as `SMSRefuted` zero-counts: `E₀` on
each order `18 ≤ n ≤ 30`, and `E₁` or `E₂` on each order `31 ≤ n ≤ 40`. The orders `n ≤ 15`
(Royle) and `n ∈ {16, 17}` are discharged in Lean. -/
theorem theorem51_part1_of_sms
    (hE0 : ∀ n, 17 < n → n ≤ 30 → SMSRefuted n (fun G _ => SatE0 G))
    (hE12 : ∀ n, 31 ≤ n → n ≤ 40 →
      SMSRefuted n (fun G _ => SatE1 G) ∨ SMSRefuted n (fun G _ => SatE2 G)) :
    DucoffeDumitruOrder40.{u} :=
  theorem51_part1_of_sms_from 17 (fun _ hn G _ => not_isMinCounterexample_of_le_17 hn G) hE0 hE12

/-- **Exact residual from the Table 1 search outcomes.** The `SMSRefuted` zero-counts of
Table 1 (`E₀` on `18 ≤ n ≤ 30`, `E₁` or `E₂` on `31 ≤ n ≤ 40`) imply `DucoffeDumitruMin 17 40`. -/
theorem ducoffeDumitruMin_17_40_of_sms
    (hE0 : ∀ n, 17 < n → n ≤ 30 → SMSRefuted n (fun G _ => SatE0 G))
    (hE12 : ∀ n, 31 ≤ n → n ≤ 40 →
      SMSRefuted n (fun G _ => SatE1 G) ∨ SMSRefuted n (fun G _ => SatE2 G)) :
    DucoffeDumitruMin 17 40 := fun n h17 h40 G _ hG => by
  by_cases h30 : n ≤ 30
  · exact sms_complete (fun _ _ _ _ e h => h.of_iso e) (hE0 n h17 h30) G
      hG.toIsCounterexample.satE0 hG.no_dyadic
  · rcases hE12 n (by omega) h40 with h1 | h2
    · exact sms_complete (fun _ _ _ _ e h => h.of_iso e) h1 G hG.satE1 hG.no_dyadic
    · exact sms_complete (fun _ _ _ _ e h => h.of_iso e) h2 G hG.satE2 hG.no_dyadic

/-! ### General orders through 26 -/

/-- The first eleven orders of the former residual are now unconditional. -/
theorem ducoffeDumitruMin_15_26 : DucoffeDumitruMin 15 26 := by
  intro n _ hn G _ hG
  have h27 := hG.twentyseven_le_card
  rw [Fintype.card_fin] at h27
  omega

theorem ducoffeDumitruMin_15_of_26 {hi : ℕ} (h : DucoffeDumitruMin 26 hi) :
    DucoffeDumitruMin 15 hi := fun n h15 hhi G _ => by
  by_cases h26 : 26 < n
  · exact h n h26 hhi G
  · exact ducoffeDumitruMin_15_26 n h15 (by omega) G

theorem ducoffeDumitruOrder40_of_min26 (h : DucoffeDumitruMin 26 40) :
    DucoffeDumitruOrder40 :=
  ducoffeDumitruOrder40_of_min15 (ducoffeDumitruMin_15_of_26 h)

/-- Only the four E₀ orders 27–30 and the ten E₁/E₂ orders 31–40 are hypotheses.
The remaining positive E₀ orders are independently discharged by the symmetric checker. -/
theorem theorem51_part1_of_sms26
    (hE0 : ∀ n, 26 < n → n ≤ 30 → SMSRefuted n (fun G _ => SatE0 G))
    (hE12 : ∀ n, 31 ≤ n → n ≤ 40 →
      SMSRefuted n (fun G _ => SatE1 G) ∨ SMSRefuted n (fun G _ => SatE2 G)) :
    DucoffeDumitruOrder40.{u} := by
  refine theorem51_part1_of_sms ?_ hE12
  intro n h17 h30
  by_cases h26 : 26 < n
  · exact hE0 n h26 h30
  · exact smsRefuted_E0_of_le_26 (by omega) (by omega)

/-! ### General orders through 33 and the remaining Table 1 rows -/

theorem ducoffeDumitruMin_15_33 : DucoffeDumitruMin 15 33 := by
  intro n _ hn G _ hG
  have h34 := hG.thirtyfour_le_card
  rw [Fintype.card_fin] at h34
  omega

theorem ducoffeDumitruMin_15_of_33 {hi : ℕ} (h : DucoffeDumitruMin 33 hi) :
    DucoffeDumitruMin 15 hi := fun n h15 hhi G _ => by
  by_cases h33 : 33 < n
  · exact h n h33 hhi G
  · exact ducoffeDumitruMin_15_33 n h15 (by omega) G

theorem ducoffeDumitruOrder40_of_min33 (h : DucoffeDumitruMin 33 40) :
    DucoffeDumitruOrder40 :=
  ducoffeDumitruOrder40_of_min15 (ducoffeDumitruMin_15_of_33 h)

/-- Either Section 5 encoding suffices at each remaining order, independently. -/
theorem ducoffeDumitruMin_33_of_sms {hi : ℕ}
    (h : ∀ n, 33 < n → n ≤ hi →
      SMSRefuted n (fun G _ => SatE1 G) ∨ SMSRefuted n (fun G _ => SatE2 G)) :
    DucoffeDumitruMin 33 hi := by
  intro n hn hl G _ hG
  rcases h n hn hl with h1 | h2
  · exact sms_complete (fun _ _ _ _ e hp => hp.of_iso e) h1 G hG.satE1 hG.no_dyadic
  · exact sms_complete (fun _ _ _ _ e hp => hp.of_iso e) h2 G hG.satE2 hG.no_dyadic

theorem theorem51_part1_of_sms33
    (h : ∀ n, 33 < n → n ≤ 40 →
      SMSRefuted n (fun G _ => SatE1 G) ∨ SMSRefuted n (fun G _ => SatE2 G)) :
    DucoffeDumitruOrder40.{u} :=
  ducoffeDumitruOrder40_of_min33 (ducoffeDumitruMin_33_of_sms h)

open TableOne in
theorem ducoffeDumitruMin_33_of_tableOne {hi : ℕ}
    (h : ∀ n, 33 < n → n ≤ hi → Refutation (e1 n) ∨ Refutation (e2 n)) :
    DucoffeDumitruMin 33 hi :=
  ducoffeDumitruMin_33_of_sms fun n hn hl =>
    (h n hn hl).imp refutation_e1.mp (refutation_e2 (by omega)).mp

/-- A smaller graph-level target. The cap applies to the minimal counterexample,
whose degree profile may differ from the original graph's. -/
theorem ducoffeDumitruMin_33_of_bounded {hi : ℕ} (hhi : hi ≤ 40)
    (h : ∀ n, 33 < n → n ≤ hi → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree < degreeCutoff n → ¬IsReducedMinCounterexample G) :
    DucoffeDumitruMin 33 hi := by
  intro n hn hl G _ hG
  have hd := hG.maxDegree_lt_cutoff (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hd
  exact h n hn hl G hd hG.isReduced

/-! ### The order-38 exclusion and the two remaining orders of Theorem 5.1(1) -/

theorem ducoffeDumitruMin_15_38 : DucoffeDumitruMin 15 38 := by
  intro n _ hn G _ hG
  have h39 := hG.thirtynine_le_card
  rw [Fintype.card_fin] at h39
  omega

theorem ducoffeDumitruMin_33_38 : DucoffeDumitruMin 33 38 :=
  fun n hn hl G _ => ducoffeDumitruMin_15_38 n (by omega) hl G

theorem ducoffeDumitruMin_15_of_38 {hi : ℕ} (h : DucoffeDumitruMin 38 hi) :
    DucoffeDumitruMin 15 hi := by
  intro n h15 hhi G _
  by_cases hn : 38 < n
  · exact h n hn hhi G
  · exact ducoffeDumitruMin_15_38 n h15 (by omega) G

theorem ducoffeDumitruOrder40_of_min38 (h : DucoffeDumitruMin 38 40) :
    DucoffeDumitruOrder40 :=
  ducoffeDumitruOrder40_of_min15 (ducoffeDumitruMin_15_of_38 h)

/-- The choice of encoding may be made separately at 39 and 40. -/
theorem theorem51_part1_of_sms38
    (h : ∀ n, 38 < n → n ≤ 40 →
      SMSRefuted n (fun G _ => SatE1 G) ∨ SMSRefuted n (fun G _ => SatE2 G)) :
    DucoffeDumitruOrder40.{u} := by
  apply theorem51_part1_of_sms33
  intro n hn hl
  by_cases h38 : n ≤ 38
  · exact Or.inl (smsRefuted_E1_of_le_38 (by omega) h38)
  · exact h n (by omega) hl

open TableOne in
theorem theorem51_part1_of_tableOne38
    (h : ∀ n, 38 < n → n ≤ 40 → Refutation (e1 n) ∨ Refutation (e2 n)) :
    DucoffeDumitruOrder40.{u} :=
  theorem51_part1_of_sms38 fun n hn hl =>
    (h n hn hl).imp refutation_e1.mp (refutation_e2 (by omega)).mp

open Gate TableOne in
/-- At each order we may limit the search to graphs of maximum degree at most nine. -/
theorem theorem51_part1_of_boundedTableOne38
    (h : ∀ n, 38 < n → n ≤ 40 →
      Refutation (both (e1 n) (below n)) ∨ Refutation (both (e2 n) (below n))) :
    DucoffeDumitruOrder40.{u} :=
  theorem51_part1_of_tableOne38 fun n hn hl =>
    (h n hn hl).imp (split_e1 hl).2.mp (split_e2 (by omega) hl).2.mp

/-- In the two outstanding rows only maximum degrees at most nine remain. -/
theorem theorem51_part1_of_bounded38
    (h : ∀ n, 38 < n → n ≤ 40 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ 9 → ¬IsReducedMinCounterexample G) : DucoffeDumitruOrder40.{u} := by
  apply ducoffeDumitruOrder40_of_min38
  intro n hn hl G _ hG
  have hd := covered40.maxDegree_lt hG (by simpa)
  exact h n hn hl G (by omega) hG.isReduced

end DucoffeDumitru

end MathProofs.ErdosGyarfas.DiameterFour
