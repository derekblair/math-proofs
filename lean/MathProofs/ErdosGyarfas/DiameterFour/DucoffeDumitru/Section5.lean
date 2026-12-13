import MathProofs.ErdosGyarfas.DiameterFour.Statements
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Doubling
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Connectivity
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Conjectures

/-!
# Ducoffe–Dumitru Section 5: SMS encodings, sequential counters, and Theorem 5.1 coverage (PR #140)

Formalizes the search model and coverage implications of Section 5 of Ducoffe–Dumitru,
*Towards a more structured search for Erdős–Gyárfás counter-examples*, arXiv:2609.28594v1:

* **§5.1 Search model (`AvoidsRealizableDyadicCycles`, `IsLexMin`, `sms_complete`):**
  * equivalence between avoiding all power-of-two cycles of realizable length `4 ≤ 2^k ≤ n` and
    `¬HasDyadicCycle G` (`avoidsRealizableDyadicCycles_iff_not_hasDyadicCycle`);
  * upper-triangular adjacency bit-vector encoding `adjBits` / `adjWord`, proved order-isomorphic
    to lexicographic order (`adjWord_lt_iff_lex`);
  * existence of a lexicographically minimal representative in every isomorphism class
    (`exists_lexMin_iso`) and completeness of any inconclusive-retaining minimality propagator for
    any relabeling-invariant predicate (`sms_complete`);
* **§5.2 Relabeling-invariant constraints, encodings `E₀`–`E₅`, and sequential-counter CNF:**
  * all nine constraints `(D), (K), (R₁), (R₂), (C₁), (C₂), (C₃), (B), (N)`, proved invariant under
    graph isomorphisms;
  * the two §5.2 implementation remarks: under `(D) + (R₁)`, vertices with two `H`-neighbours are
    precisely `L₂` (`lowVertsOf_two_eq_filter_two_high_nbrs`), and fixing vertex `0`'s colour loses
    no bipartite graph (`isBipartite_iff_exists_coloring_at`);
  * propositional CNF semantics (`Lit`, `Clause`, `CNF`, `evalCNF`), exact bidirectional sequential
    counters (`seqCounterCNF`, `seqCounter_sound`, `seqCounter_complete`), equisatisfiability of
    cardinality encodings (`atLeastCNF`, `atMostCNF`), and bipartite colouring CNF
    (`bipartiteCNF_equisat`);
  * soundness of `E₀`–`E₅` across general graphs, arbitrary monotone (subgraph-hereditary) graph
    classes (`IsMonotoneClass`, `IsMinClassCounterexample.satE1`, `IsMinBipartiteCounterexample.satE3`),
    and cubic graphs (`IsMinCubicCounterexample.connected`, `IsMinCubicCounterexample.satE5`);
* **§5.3 Coverage (Proof of Theorem 5.1):**
  * Part (1): `theorem51_part1_of_sms_from` (general graphs `n ≤ 40`, matching Table 1: `E₀` on
    `lo + 1 .. 30` and `E₁`/`E₂` on `31 .. 40`, plus `ducoffeDumitruOrder40_of_sms_E2` for `E₂` alone);
  * Part (2): `theorem51_part2_of_sms` (bipartite graphs `n ≤ 66`, matching Table 2: `E₃` on
    `41 .. 66`);
  * Part (3): `theorem51_part3_of_sms` (cubic graphs `n ≤ 48`, matching Table 3: `E₄`/`E₅` on even
    `42 .. 48`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

open SimpleGraph Finset

universe u v

/-! ### Section 5.1: Realizable dyadic cycles -/

section RealizableDyadic

variable {V : Type u} [Fintype V]

/-- Every simple cycle of a finite simple graph has length in `[3, |V|]`. -/
theorem HasCycleOfLength.three_le_and_le_card {G : SimpleGraph V} {m : ℕ}
    (h : HasCycleOfLength G m) : 3 ≤ m ∧ m ≤ Fintype.card V := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := h
  refine ⟨hc.three_le_length, ?_⟩
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen : c.support.tail.length = c.length := by
    have hs := c.length_support
    cases hsup : c.support with
    | nil => exact absurd hsup (List.ne_nil_of_length_pos (by omega))
    | cons _ tl => simp [hsup] at hs ⊢; omega
  calc c.length = c.support.tail.length := hlen.symm
    _ = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Avoiding all power-of-two cycles of realizable length `4 ≤ 2^k ≤ |V(G)|` (Ducoffe–Dumitru
§5.1). -/
def AvoidsRealizableDyadicCycles (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 2 ≤ k → 2 ^ k ≤ Fintype.card V → ¬HasCycleOfLength G (2 ^ k)

/-- Avoiding all realizable power-of-two cycles is equivalent to having no dyadic cycle. -/
theorem avoidsRealizableDyadicCycles_iff_not_hasDyadicCycle (G : SimpleGraph V) :
    AvoidsRealizableDyadicCycles G ↔ ¬HasDyadicCycle G := by
  constructor
  · rintro h ⟨k, hk⟩
    obtain ⟨h3, hle⟩ := HasCycleOfLength.three_le_and_le_card hk
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k ≤ 1 := by omega
      have hpow : 2 ^ k ≤ 2 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;> decide
      omega
    exact h k hk2 hle hk
  · intro hno k _ _ hk
    exact hno ⟨k, hk⟩

theorem avoidsRealizableDyadicCycles_iff_of_iso {W : Type v} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    AvoidsRealizableDyadicCycles G ↔ AvoidsRealizableDyadicCycles H := by
  rw [avoidsRealizableDyadicCycles_iff_not_hasDyadicCycle,
    avoidsRealizableDyadicCycles_iff_not_hasDyadicCycle, hasDyadicCycle_iff_of_iso e]

end RealizableDyadic

/-! ### Section 5.1: Lexicographically minimal adjacency matrices and SMS completeness -/

section LexMinSMS

/-- Big-endian natural number value of a list of Booleans (`false ↦ 0`, `true ↦ 1`). -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + bitsToNat bs

theorem bitsToNat_lt_two_pow : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt_two_pow bs
    cases b <;> simp [bitsToNat, Nat.pow_succ] <;> omega

/-- Strict lexicographic comparison on Booleans (`false < true`). -/
def boolLt (a b : Bool) : Prop := a = false ∧ b = true

/-- On bit-lists of equal length, `bitsToNat` preserves exact lexicographic order. -/
theorem bitsToNat_lt_iff_lex : ∀ {bs₁ bs₂ : List Bool}, bs₁.length = bs₂.length →
    (bitsToNat bs₁ < bitsToNat bs₂ ↔ List.Lex boolLt bs₁ bs₂)
  | [], [], _ => by
    simp only [bitsToNat, lt_self_iff_false, false_iff]
    intro h; cases h
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b₁ :: r₁, b₂ :: r₂, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have h1 : bitsToNat r₁ < 2 ^ r₂.length := hlen ▸ bitsToNat_lt_two_pow r₁
    have h2 : bitsToNat r₂ < 2 ^ r₂.length := bitsToNat_lt_two_pow r₂
    have ih := bitsToNat_lt_iff_lex hlen
    cases b₁ <;> cases b₂
    · simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      rw [ih]
      constructor
      · exact List.Lex.cons
      · intro h; cases h with
        | rel hr => exact absurd hr.2 (by decide)
        | cons h' => exact h'
    · simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul, hlen]
      constructor
      · intro _; exact List.Lex.rel ⟨rfl, rfl⟩
      · intro _; omega
    · simp only [bitsToNat, ↓reduceIte, one_mul, Bool.false_eq_true, zero_mul, zero_add, hlen]
      constructor
      · intro h; omega
      · intro h; cases h with
        | rel hr => exact absurd hr.1 (by decide)
    · simp only [bitsToNat, ↓reduceIte, one_mul, hlen, add_lt_add_iff_left]
      rw [ih]
      constructor
      · exact List.Lex.cons
      · intro h; cases h with
        | rel hr => exact absurd hr.1 (by decide)
        | cons h' => exact h'

/-- Upper-triangular pairs `(i, j)` with `i < j` on `Fin n` in lexicographic order. -/
def upperPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j)).map fun j => (i, j)

/-- Upper-triangular adjacency bit-vector of a graph on `Fin n`. -/
def adjBits {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List Bool :=
  (upperPairs n).map fun p => decide (G.Adj p.1 p.2)

/-- Big-endian lexicographic key of the upper-triangular adjacency matrix of `G`. -/
def adjWord {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  bitsToNat (adjBits G)

theorem adjBits_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (adjBits G).length = (upperPairs n).length :=
  List.length_map _

/-- Comparing `adjWord` is equivalent to lexicographic comparison of upper-triangular adjacency
matrices. -/
theorem adjWord_lt_iff_lex {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    adjWord G < adjWord H ↔ List.Lex boolLt (adjBits G) (adjBits H) :=
  bitsToNat_lt_iff_lex (by rw [adjBits_length, adjBits_length])

theorem adjWord_congr {n : ℕ} (G : SimpleGraph (Fin n))
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @adjWord n G inst₁ = @adjWord n G inst₂ := by
  have h : inst₁ = inst₂ := Subsingleton.elim inst₁ inst₂
  subst h; rfl

theorem adjWord_eq_of_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (instG : DecidableRel G.Adj) (instH : DecidableRel H.Adj) (h : G = H) :
    @adjWord n G instG = @adjWord n H instH := by
  subst h; exact adjWord_congr G instG instH

/-- Explicit `DecidableRel` instance on `G.comap σ` induced by `[DecidableRel G.Adj]`. -/
abbrev comapDec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n)) :
    DecidableRel (G.comap σ).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj (σ u) (σ v)))

/-- A graph `G` on `Fin n` is **lexicographically minimal** (`IsLexMin G`) in its isomorphism class
if no vertex relabeling `σ ∈ S_n` produces a lexicographically smaller adjacency matrix. -/
def IsLexMin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ σ : Equiv.Perm (Fin n), @adjWord n G _ ≤ @adjWord n (G.comap σ) (comapDec G σ)

/-- Every graph on `Fin n` is isomorphic to a lexicographically minimal graph on `Fin n`. -/
theorem exists_lexMin_iso {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ (H : SimpleGraph (Fin n)) (inst : DecidableRel H.Adj),
      Nonempty (G ≃g H) ∧ @IsLexMin n H inst := by
  classical
  let f : Equiv.Perm (Fin n) → ℕ := fun σ => @adjWord n (G.comap σ) (comapDec G σ)
  have hex : ∃ m : ℕ, ∃ σ : Equiv.Perm (Fin n), f σ = m := ⟨f (Equiv.refl _), Equiv.refl _, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨σ₀, hσ₀⟩ := Nat.find_spec hex
  let H : SimpleGraph (Fin n) := G.comap σ₀
  let instH : DecidableRel H.Adj := comapDec G σ₀
  refine ⟨H, instH, ⟨(comapIso G σ₀).symm⟩, fun τ => ?_⟩
  have hcomap : H.comap τ = G.comap (τ.trans σ₀) := by ext u v; rfl
  have heq : @adjWord n (H.comap τ) (@comapDec n H instH τ) = f (τ.trans σ₀) :=
    adjWord_eq_of_eq _ _ hcomap
  change f σ₀ ≤ @adjWord n (H.comap τ) (@comapDec n H instH τ)
  rw [hσ₀, heq]
  exact Nat.find_min' hex ⟨τ.trans σ₀, rfl⟩

/-- The **semantic SMS zero-count condition** for predicate `P` on `Fin n` (Ducoffe–Dumitru §5.1):
there exists an inconclusive-retaining minimality filter `F` (retaining every lexicographically
minimal graph, and possibly non-minimal inconclusive branches) such that no graph on `Fin n`
retained by `F` simultaneously satisfies `P` and avoids all realizable dyadic cycles. -/
def SMSRefuted (n : ℕ) (P : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Prop) : Prop :=
  ∃ F : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Prop,
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsLexMin G → F G) ∧
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      F G → P G → AvoidsRealizableDyadicCycles G → False)

/-- **SMS completeness (Ducoffe–Dumitru §5.1).** If `P` is invariant under vertex relabeling
(graph isomorphism) and the SMS search for `P` on `Fin n` reports count zero (`SMSRefuted n P`),
then no graph on `Fin n` satisfies `P` while avoiding all dyadic cycles. -/
theorem sms_complete {n : ℕ}
    {P : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Prop}
    (hP_iso : ∀ (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj],
      G ≃g H → P G → P H)
    (hSMS : SMSRefuted n P)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hPG : P G) (hno : ¬HasDyadicCycle G) : False := by
  obtain ⟨F, hF_lex, hF_zero⟩ := hSMS
  obtain ⟨H, instH, ⟨iso⟩, hlex⟩ := exists_lexMin_iso G
  have hPH : @P H instH := hP_iso G H iso hPG
  have hnoH : AvoidsRealizableDyadicCycles H :=
    (avoidsRealizableDyadicCycles_iff_not_hasDyadicCycle H).mpr
      (by rwa [← hasDyadicCycle_iff_of_iso iso])
  exact hF_zero H (hF_lex H hlex) hPH hnoH

end LexMinSMS

/-! ### Section 5.2: Relabeling-invariant constraints and encodings `E₀`–`E₅` -/

section Encodings

section Defs

variable {V : Type u} [Fintype V]

/-- `(D)`: every vertex has degree at least three. -/
def CondD (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, 3 ≤ G.degree v

/-- `(K)`: every vertex has degree exactly three (cubic). -/
def CondK (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v = 3

/-- `(R₁)`: no edge joins two vertices of degree at least four. -/
def CondR1 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u ∈ highVerts G, ∀ v ∈ highVerts G, ¬G.Adj u v

/-- `(R₂)`: every vertex of degree three has a neighbour of degree three. -/
def CondR2 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v ∈ lowVerts G, ∃ u ∈ lowVerts G, G.Adj v u

/-- `(C₁)`: `h ≤ ⌊n / 3⌋` (equivalently `3 * |H| ≤ n`). -/
def CondC1 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  #(highVerts G) ≤ Fintype.card V / 3

/-- `(C₂)`: `h ≤ ⌊n / 3⌋ - 1` (equivalently `3 * |H| + 3 ≤ n`). -/
def CondC2 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  3 * #(highVerts G) + 3 ≤ Fintype.card V

/-- `(C₃)`: `|L₂| ≤ max(0, 2h - 3)` (in `ℕ` truncated subtraction, `2 * |H| - 3 = max(0, 2h - 3)`). -/
def CondC3 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  #(lowVertsOf G 2) ≤ 2 * #(highVerts G) - 3

end Defs

/-- `(B)`: the graph is bipartite. -/
def CondB {V : Type u} (G : SimpleGraph V) : Prop :=
  IsBipartite G

/-- `(N)`: the graph is connected. -/
def CondN {V : Type u} (G : SimpleGraph V) : Prop :=
  G.Connected

section Remarks

variable {V : Type u} [Fintype V]

theorem condC1_iff_three_mul (G : SimpleGraph V) [DecidableRel G.Adj] :
    CondC1 G ↔ 3 * #(highVerts G) ≤ Fintype.card V := by
  unfold CondC1; omega

theorem condC1_iff_two_mul_le_three_mul_low {G : SimpleGraph V} [DecidableRel G.Adj]
    (hD : CondD G) : CondC1 G ↔ 2 * Fintype.card V ≤ 3 * #(lowVerts G) := by
  rw [condC1_iff_three_mul]
  have hsum := card_lowVerts_add_highVerts hD
  omega

theorem condC2_iff_div (G : SimpleGraph V) [DecidableRel G.Adj] (h3 : 3 ≤ Fintype.card V) :
    CondC2 G ↔ #(highVerts G) ≤ Fintype.card V / 3 - 1 := by
  unfold CondC2; omega

/-- **Ducoffe–Dumitru §5.2 remark on `(C₃)`:** under `(D)` and `(R₁)`, a vertex has exactly two
neighbours of degree at least four if and only if it belongs to `L₂`. Thus the SAT encoding counts
`L₂` directly without testing `d(v) = 3`. -/
theorem lowVertsOf_two_eq_filter_two_high_nbrs {G : SimpleGraph V} [DecidableRel G.Adj]
    (hD : CondD G) (hR1 : CondR1 G) :
    lowVertsOf G 2 =
      Finset.univ.filter (fun v : V =>
        #(Finset.univ.filter fun u : V => G.Adj v u ∧ 4 ≤ G.degree u) = 2) := by
  ext v
  simp only [mem_lowVertsOf, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro h2
  have hge := hD v
  by_contra hne
  have hvH : v ∈ highVerts G := mem_highVerts.mpr (by omega)
  have hpos : 0 < #(Finset.univ.filter fun u : V => G.Adj v u ∧ 4 ≤ G.degree u) := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hu
  exact hR1 v hvH u (mem_highVerts.mpr hu.2.2) hu.2.1

/-- Encoding `E₀ = (D)`. -/
def SatE0 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop := CondD G

/-- Encoding `E₁ = (D), (R₁), (R₂), (C₁)`. -/
def SatE1 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  CondD G ∧ CondR1 G ∧ CondR2 G ∧ CondC1 G

/-- Encoding `E₂ = (D), (R₁), (R₂), (C₂), (C₃)`. -/
def SatE2 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  CondD G ∧ CondR1 G ∧ CondR2 G ∧ CondC2 G ∧ CondC3 G

/-- Encoding `E₃ = (D), (R₁), (R₂), (C₁), (B)`. -/
def SatE3 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  CondD G ∧ CondR1 G ∧ CondR2 G ∧ CondC1 G ∧ CondB G

/-- Encoding `E₄ = (K)`. -/
def SatE4 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop := CondK G

/-- Encoding `E₅ = (K), (N)`. -/
def SatE5 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop := CondK G ∧ CondN G

end Remarks

/-- **Ducoffe–Dumitru §5.2 remark on `(B)` symmetry breaking:** fixing the colour of an arbitrary
distinguished vertex `v₀` to `false` excludes no bipartite graph. -/
theorem isBipartite_iff_exists_coloring_at {V : Type u} {G : SimpleGraph V} (v₀ : V) :
    IsBipartite G ↔ ∃ f : V → Bool, f v₀ = false ∧ ∀ u v : V, G.Adj u v → f u ≠ f v := by
  constructor
  · rintro ⟨f, hf⟩
    by_cases h0 : f v₀ = false
    · exact ⟨f, h0, hf⟩
    · refine ⟨fun v => !(f v), by cases h : f v₀ <;> simp_all, fun u v huv => ?_⟩
      intro heq
      have hne := hf u v huv
      cases hu : f u <;> cases hv : f v <;> simp_all
  · rintro ⟨f, _, hf⟩
    exact ⟨f, hf⟩

/-! #### Relabeling (isomorphism) invariance of all nine constraints and six encodings -/

section IsoInvariancePure

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

theorem CondB.of_iso (e : G ≃g H) (h : CondB G) : CondB H := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun w => f (e.symm w), fun u v huv => hf _ _ (e.symm.map_rel_iff.mpr huv)⟩

theorem CondN.of_iso (e : G ≃g H) (h : CondN G) : CondN H :=
  { preconnected := fun u v => by
      obtain ⟨p⟩ := h.preconnected (e.symm u) (e.symm v)
      exact ⟨(p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
    nonempty := h.nonempty.map e }

end IsoInvariancePure

section IsoInvariance

variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem card_highVerts_of_iso (e : G ≃g H) : #(highVerts G) = #(highVerts H) := by
  refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
  · intro u hu; rw [mem_highVerts] at hu ⊢; rwa [e.degree_eq u]
  · intro u₁ _ u₂ _ h; exact e.injective h
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_highVerts] at hw ⊢; rwa [e.symm.degree_eq w]

theorem card_lowVerts_of_iso (e : G ≃g H) : #(lowVerts G) = #(lowVerts H) := by
  refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
  · intro u hu; rw [mem_lowVerts] at hu ⊢; rwa [e.degree_eq u]
  · intro u₁ _ u₂ _ h; exact e.injective h
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_lowVerts] at hw ⊢; rwa [e.symm.degree_eq w]

theorem card_lowVertsOf_of_iso (e : G ≃g H) (i : ℕ) :
    #(lowVertsOf G i) = #(lowVertsOf H i) := by
  have hnbr : ∀ v : V,
      #(Finset.univ.filter fun u : V => G.Adj v u ∧ 4 ≤ G.degree u) =
      #(Finset.univ.filter fun u : W => H.Adj (e v) u ∧ 4 ≤ H.degree u) := by
    intro v
    refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, e.map_rel_iff.mpr hu.2.1, by rw [e.degree_eq u]; exact hu.2.2⟩
    · intro u₁ _ u₂ _ h; exact e.injective h
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply w⟩
      · have := e.symm.map_rel_iff.mpr hw.2.1; simpa using this
      · rw [e.symm.degree_eq w]; exact hw.2.2
  refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
  · intro v hv
    rw [mem_lowVertsOf] at hv ⊢
    exact ⟨by rw [e.degree_eq v]; exact hv.1, by rw [← hnbr v]; exact hv.2⟩
  · intro v₁ _ v₂ _ h; exact e.injective h
  · intro w hw
    rw [mem_lowVertsOf] at hw
    refine ⟨e.symm w, mem_lowVertsOf.mpr ⟨by rw [e.symm.degree_eq w]; exact hw.1, ?_⟩,
      e.apply_symm_apply w⟩
    have := hnbr (e.symm w)
    rw [e.apply_symm_apply w] at this
    rw [this]; exact hw.2

theorem CondD.of_iso (e : G ≃g H) (h : CondD G) : CondD H := fun w => by
  have := h (e.symm w); rwa [e.symm.degree_eq w] at this

theorem CondK.of_iso (e : G ≃g H) (h : CondK G) : CondK H := fun w => by
  have := h (e.symm w); rwa [e.symm.degree_eq w] at this

theorem CondR1.of_iso (e : G ≃g H) (h : CondR1 G) : CondR1 H := fun u hu v hv huv => by
  have hu' : e.symm u ∈ highVerts G := by
    rw [mem_highVerts] at hu ⊢; rwa [e.symm.degree_eq u]
  have hv' : e.symm v ∈ highVerts G := by
    rw [mem_highVerts] at hv ⊢; rwa [e.symm.degree_eq v]
  exact h _ hu' _ hv' (e.symm.map_rel_iff.mpr huv)

theorem CondR2.of_iso (e : G ≃g H) (h : CondR2 G) : CondR2 H := fun w hw => by
  have hw' : e.symm w ∈ lowVerts G := by
    rw [mem_lowVerts] at hw ⊢; rwa [e.symm.degree_eq w]
  obtain ⟨u, hu, hwu⟩ := h (e.symm w) hw'
  refine ⟨e u, ?_, ?_⟩
  · rw [mem_lowVerts] at hu ⊢; rwa [e.degree_eq u]
  · have := e.map_rel_iff.mpr hwu; simpa using this

theorem CondC1.of_iso (e : G ≃g H) (h : CondC1 G) : CondC1 H := by
  unfold CondC1 at h ⊢
  rw [← card_highVerts_of_iso e, ← Fintype.card_congr e.toEquiv]
  exact h

theorem CondC2.of_iso (e : G ≃g H) (h : CondC2 G) : CondC2 H := by
  unfold CondC2 at h ⊢
  rw [← card_highVerts_of_iso e, ← Fintype.card_congr e.toEquiv]
  exact h

theorem CondC3.of_iso (e : G ≃g H) (h : CondC3 G) : CondC3 H := by
  unfold CondC3 at h ⊢
  rw [← card_lowVertsOf_of_iso e 2, ← card_highVerts_of_iso e]
  exact h

theorem SatE0.of_iso (e : G ≃g H) (h : SatE0 G) : SatE0 H := CondD.of_iso e h

theorem SatE1.of_iso (e : G ≃g H) (h : SatE1 G) : SatE1 H :=
  ⟨h.1.of_iso e, h.2.1.of_iso e, h.2.2.1.of_iso e, h.2.2.2.of_iso e⟩

theorem SatE2.of_iso (e : G ≃g H) (h : SatE2 G) : SatE2 H :=
  ⟨h.1.of_iso e, h.2.1.of_iso e, h.2.2.1.of_iso e, h.2.2.2.1.of_iso e, h.2.2.2.2.of_iso e⟩

theorem SatE3.of_iso (e : G ≃g H) (h : SatE3 G) : SatE3 H :=
  ⟨h.1.of_iso e, h.2.1.of_iso e, h.2.2.1.of_iso e, h.2.2.2.1.of_iso e, CondB.of_iso e h.2.2.2.2⟩

theorem SatE4.of_iso (e : G ≃g H) (h : SatE4 G) : SatE4 H := CondK.of_iso e h

theorem SatE5.of_iso (e : G ≃g H) (h : SatE5 G) : SatE5 H :=
  ⟨CondK.of_iso e h.1, CondN.of_iso e h.2⟩

end IsoInvariance

end Encodings

/-! ### Section 5.2: Propositional CNF, sequential counters, and bipartite encoding -/

section PropositionalCNF

/-- A propositional literal over variable type `α`. -/
inductive Lit (α : Type*)
  | pos (v : α)
  | neg (v : α)
  deriving DecidableEq

/-- Negation of a literal. -/
def Lit.negate {α : Type*} : Lit α → Lit α
  | .pos v => .neg v
  | .neg v => .pos v

/-- Map a literal along a variable renaming `f : α → β`. -/
def Lit.map {α β : Type*} (f : α → β) : Lit α → Lit β
  | .pos v => .pos (f v)
  | .neg v => .neg (f v)

/-- A disjunctive clause of literals. -/
abbrev Clause (α : Type*) := List (Lit α)

/-- A propositional formula in conjunctive normal form. -/
abbrev CNF (α : Type*) := List (Clause α)

/-- Evaluate a literal under a Boolean assignment `σ`. -/
def evalLit {α : Type*} (σ : α → Bool) : Lit α → Bool
  | .pos v => σ v
  | .neg v => !(σ v)

theorem evalLit_pos {α : Type*} (σ : α → Bool) (v : α) :
    evalLit σ (.pos v) = σ v := rfl

attribute [local simp] evalLit_pos

theorem evalLit_neg {α : Type*} (σ : α → Bool) (v : α) :
    evalLit σ (.neg v) = !(σ v) := rfl

attribute [local simp] evalLit_neg

theorem evalLit_negate {α : Type*} (σ : α → Bool) (l : Lit α) :
    evalLit σ l.negate = !(evalLit σ l) := by
  cases l <;> simp [Lit.negate]

attribute [local simp] evalLit_negate

theorem evalLit_map {α β : Type*} (σ : β → Bool) (f : α → β) (l : Lit α) :
    evalLit σ (l.map f) = evalLit (σ ∘ f) l := by
  cases l <;> rfl

attribute [local simp] evalLit_map

/-- Evaluate a clause (true iff at least one literal evaluates to `true`). -/
def evalClause {α : Type*} (σ : α → Bool) (c : Clause α) : Bool :=
  c.any (evalLit σ)

/-- Evaluate a CNF formula (true iff every clause evaluates to `true`). -/
def evalCNF {α : Type*} (σ : α → Bool) (φ : CNF α) : Bool :=
  φ.all (evalClause σ)

theorem evalCNF_iff {α : Type*} (σ : α → Bool) (φ : CNF α) :
    evalCNF σ φ = true ↔ ∀ c ∈ φ, ∃ l ∈ c, evalLit σ l = true := by
  simp [evalCNF, evalClause, List.all_eq_true, List.any_eq_true]

theorem evalCNF_append {α : Type*} (σ : α → Bool) (φ₁ φ₂ : CNF α) :
    evalCNF σ (φ₁ ++ φ₂) = (evalCNF σ φ₁ && evalCNF σ φ₂) := by
  simp [evalCNF, List.all_append]

/-! #### Exact bidirectional Tseitin gates for sequential counters -/

/-- `v ↔ l`. -/
def iffLitCNF {β : Type*} (v : β) (l : Lit β) : CNF β :=
  [[.neg v, l], [.pos v, l.negate]]

/-- `v ↔ (a ∨ b)`. -/
def iffOrCNF {β : Type*} (v : β) (a b : Lit β) : CNF β :=
  [[.neg v, a, b], [.pos v, a.negate], [.pos v, b.negate]]

/-- `v ↔ (a ∨ (b ∧ c))`. -/
def iffOrAndCNF {β : Type*} (v : β) (a b c : Lit β) : CNF β :=
  [[.neg v, a, b], [.neg v, a, c], [.pos v, a.negate], [.pos v, b.negate, c.negate]]

theorem evalCNF_iffLitCNF {β : Type*} (σ : β → Bool) (v : β) (l : Lit β) :
    evalCNF σ (iffLitCNF v l) = true ↔ σ v = evalLit σ l := by
  simp only [iffLitCNF, evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons,
    List.any_nil, evalLit_pos, evalLit_neg, evalLit_negate, Bool.or_false, Bool.and_true]
  cases σ v <;> cases evalLit σ l <;> decide

theorem evalCNF_iffOrCNF {β : Type*} (σ : β → Bool) (v : β) (a b : Lit β) :
    evalCNF σ (iffOrCNF v a b) = true ↔ σ v = (evalLit σ a || evalLit σ b) := by
  simp only [iffOrCNF, evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons,
    List.any_nil, evalLit_pos, evalLit_neg, evalLit_negate, Bool.or_false, Bool.and_true]
  cases σ v <;> cases evalLit σ a <;> cases evalLit σ b <;> decide

theorem evalCNF_iffOrAndCNF {β : Type*} (σ : β → Bool) (v : β) (a b c : Lit β) :
    evalCNF σ (iffOrAndCNF v a b c) = true ↔
      σ v = (evalLit σ a || (evalLit σ b && evalLit σ c)) := by
  simp only [iffOrAndCNF, evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons,
    List.any_nil, evalLit_pos, evalLit_neg, evalLit_negate, Bool.or_false, Bool.and_true]
  cases σ v <;> cases evalLit σ a <;> cases evalLit σ b <;> cases evalLit σ c <;> decide

/-! #### Bidirectional sequential counter (`Sinz` / Ducoffe–Dumitru §5.2) -/

/-- Number of true literals among `xs[0], ..., xs[i]` (inclusive). -/
def countPrefix {α : Type*} (τ : α → Bool) (xs : List (Lit α)) (i : ℕ) : ℕ :=
  ((xs.take (i + 1)).filter (fun l => evalLit τ l)).length

theorem countPrefix_zero {α : Type*} (τ : α → Bool) (xs : List (Lit α)) (h0 : 0 < xs.length) :
    countPrefix τ xs 0 = if evalLit τ xs[0] then 1 else 0 := by
  cases xs with
  | nil => simp at h0
  | cons x rest =>
    cases hx : evalLit τ x <;> simp [countPrefix, hx]

theorem countPrefix_succ {α : Type*} (τ : α → Bool) (xs : List (Lit α)) {i : ℕ}
    (hi : i + 1 < xs.length) :
    countPrefix τ xs (i + 1) = countPrefix τ xs i + if evalLit τ xs[i + 1] then 1 else 0 := by
  unfold countPrefix
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  cases hx : evalLit τ xs[i + 1] <;> simp [hx]

theorem countPrefix_last {α : Type*} (τ : α → Bool) (xs : List (Lit α)) (hne : 0 < xs.length) :
    countPrefix τ xs (xs.length - 1) = (xs.filter (fun l => evalLit τ l)).length := by
  unfold countPrefix
  have h : xs.length - 1 + 1 = xs.length := by omega
  rw [h, List.take_length]

/-- Clauses defining row `i` of the bidirectional sequential counter of width `k` for `xs`
over extended variable type `α ⊕ (ℕ × ℕ)` (auxiliary variable `Sum.inr (i, j)` represents
"`countPrefix τ xs i ≥ j + 1`"). -/
def seqCounterRow {α : Type*} (xs : List (Lit α)) (k : ℕ) (i : ℕ) (hi : i < xs.length) :
    CNF (α ⊕ (ℕ × ℕ)) :=
  match i with
  | 0 =>
    (List.range k).flatMap fun j =>
      match j with
      | 0 => iffLitCNF (.inr (0, 0)) (xs[0].map .inl)
      | j' + 1 => [[.neg (.inr (0, j' + 1))]]
  | i' + 1 =>
    (List.range k).flatMap fun j =>
      match j with
      | 0 => iffOrCNF (.inr (i' + 1, 0)) (.pos (.inr (i', 0))) (xs[i' + 1].map .inl)
      | j' + 1 =>
        iffOrAndCNF (.inr (i' + 1, j' + 1))
          (.pos (.inr (i', j' + 1))) (.pos (.inr (i', j'))) (xs[i' + 1].map .inl)

/-- Full bidirectional sequential counter CNF of width `k` on literal list `xs`. -/
def seqCounterCNF {α : Type*} (xs : List (Lit α)) (k : ℕ) : CNF (α ⊕ (ℕ × ℕ)) :=
  (List.finRange xs.length).flatMap fun i => seqCounterRow xs k i.1 i.2

/-- Canonical extension of a base assignment `τ : α → Bool` to the sequential counter variables. -/
def extendSeqCounter {α : Type*} (τ : α → Bool) (xs : List (Lit α)) : α ⊕ (ℕ × ℕ) → Bool
  | .inl a => τ a
  | .inr (i, j) => decide (j + 1 ≤ countPrefix τ xs i)

private theorem evalCNF_flatMap {β γ : Type*} (σ : γ → Bool) (l : List β) (f : β → CNF γ) :
    evalCNF σ (l.flatMap f) = true ↔ ∀ x ∈ l, evalCNF σ (f x) = true := by
  simp [evalCNF, List.all_eq_true]

/-- **Soundness of the sequential counter (Ducoffe–Dumitru §5.2):** in any model `σ` of
`seqCounterCNF xs k`, every auxiliary variable `inr (i, j)` (`i < xs.length`, `j < k`) is true
if and only if at least `j + 1` of the first `i + 1` literals evaluate to true. -/
theorem seqCounter_sound {α : Type*} (xs : List (Lit α)) (k : ℕ)
    (σ : α ⊕ (ℕ × ℕ) → Bool) (hsat : evalCNF σ (seqCounterCNF xs k) = true) :
    ∀ (i : ℕ) (_hi : i < xs.length) (j : ℕ) (_hj : j < k),
      σ (.inr (i, j)) = decide (j + 1 ≤ countPrefix (σ ∘ .inl) xs i) := by
  have hrows : ∀ (i : ℕ) (hi : i < xs.length), evalCNF σ (seqCounterRow xs k i hi) = true := by
    intro i hi
    exact (evalCNF_flatMap σ (List.finRange xs.length) _).mp hsat ⟨i, hi⟩ (List.mem_finRange _)
  intro i
  induction i with
  | zero =>
    intro hi j hj
    have hrow := (evalCNF_flatMap σ (List.range k) _).mp (hrows 0 hi) j (List.mem_range.mpr hj)
    rw [countPrefix_zero _ _ hi]
    cases j with
    | zero =>
      rw [evalCNF_iffLitCNF, evalLit_map] at hrow
      cases hx : evalLit (σ ∘ .inl) xs[0] <;> simp [hrow, hx]
    | succ j' =>
      simp only [evalCNF, evalClause, evalLit_neg, List.all_cons, List.all_nil, List.any_cons,
        List.any_nil, Bool.or_false, Bool.and_true, Bool.not_eq_true'] at hrow
      cases hx : evalLit (σ ∘ .inl) xs[0] <;> simp [hrow]
  | succ i' ih =>
    intro hi j hj
    have hi' : i' < xs.length := by omega
    have hrow := (evalCNF_flatMap σ (List.range k) _).mp (hrows (i' + 1) hi) j (List.mem_range.mpr hj)
    rw [countPrefix_succ _ _ hi]
    cases j with
    | zero =>
      rw [evalCNF_iffOrCNF, evalLit_map, evalLit_pos] at hrow
      have hprev := ih hi' 0 hj
      rw [hprev] at hrow
      rw [hrow]
      cases hx : evalLit (σ ∘ .inl) xs[i' + 1] <;>
        by_cases hc : 0 + 1 ≤ countPrefix (σ ∘ .inl) xs i' <;>
        simp [hc]
    | succ j' =>
      rw [evalCNF_iffOrAndCNF, evalLit_map, evalLit_pos, evalLit_pos] at hrow
      have hp1 := ih hi' (j' + 1) hj
      have hp2 := ih hi' j' (by omega)
      rw [hp1, hp2] at hrow
      rw [hrow]
      cases hx : evalLit (σ ∘ .inl) xs[i' + 1] <;>
        by_cases h1 : j' + 1 + 1 ≤ countPrefix (σ ∘ .inl) xs i' <;>
        by_cases h2 : j' + 1 ≤ countPrefix (σ ∘ .inl) xs i' <;>
        (simp [h1, h2]; try omega)

/-- **Completeness of the sequential counter:** every base assignment `τ : α → Bool` extends via
`extendSeqCounter τ xs` to a model of `seqCounterCNF xs k`. -/
theorem seqCounter_complete {α : Type*} (xs : List (Lit α)) (k : ℕ) (τ : α → Bool) :
    evalCNF (extendSeqCounter τ xs) (seqCounterCNF xs k) = true := by
  rw [seqCounterCNF, evalCNF_flatMap]
  intro ⟨i, hi⟩ _
  have hcomp : extendSeqCounter τ xs ∘ Sum.inl = τ := rfl
  cases i with
  | zero =>
    rw [seqCounterRow, evalCNF_flatMap]
    intro j _
    cases j with
    | zero =>
      rw [evalCNF_iffLitCNF, evalLit_map, hcomp]
      simp only [extendSeqCounter, countPrefix_zero _ _ hi]
      cases evalLit τ xs[0] <;> rfl
    | succ j' =>
      simp only [evalCNF, evalClause, evalLit_neg, List.all_cons, List.all_nil, List.any_cons,
        List.any_nil, Bool.or_false, Bool.and_true, Bool.not_eq_true', extendSeqCounter,
        countPrefix_zero _ _ hi]
      cases evalLit τ xs[0] <;> simp
  | succ i' =>
    rw [seqCounterRow, evalCNF_flatMap]
    intro j _
    cases j with
    | zero =>
      rw [evalCNF_iffOrCNF, evalLit_map, evalLit_pos, hcomp]
      simp only [extendSeqCounter, countPrefix_succ _ _ hi]
      cases evalLit τ xs[i' + 1] <;>
        by_cases hc : 0 + 1 ≤ countPrefix τ xs i' <;> simp [hc]
    | succ j' =>
      rw [evalCNF_iffOrAndCNF, evalLit_map, evalLit_pos, evalLit_pos, hcomp]
      simp only [extendSeqCounter, countPrefix_succ _ _ hi]
      cases evalLit τ xs[i' + 1] <;>
        by_cases h1 : j' + 1 + 1 ≤ countPrefix τ xs i' <;>
        by_cases h2 : j' + 1 ≤ countPrefix τ xs i' <;>
        (simp [h1, h2]; try omega)

/-- Sequential-counter CNF enforcing `k ≤ #{l ∈ xs | evalLit τ l = true}`. -/
def atLeastCNF {α : Type*} (xs : List (Lit α)) (k : ℕ) : CNF (α ⊕ (ℕ × ℕ)) :=
  if k = 0 then []
  else if xs.length < k then [[]]
  else seqCounterCNF xs k ++ [[.pos (.inr (xs.length - 1, k - 1))]]

/-- Sequential-counter CNF enforcing `#{l ∈ xs | evalLit τ l = true} ≤ k`. -/
def atMostCNF {α : Type*} (xs : List (Lit α)) (k : ℕ) : CNF (α ⊕ (ℕ × ℕ)) :=
  if xs.length ≤ k then []
  else seqCounterCNF xs (k + 1) ++ [[.neg (.inr (xs.length - 1, k))]]

/-- Exact equisatisfiability of `atLeastCNF`. -/
theorem atLeastCNF_equisat {α : Type*} (xs : List (Lit α)) (k : ℕ) (τ : α → Bool) :
    (∃ σ : α ⊕ (ℕ × ℕ) → Bool, (∀ a, σ (.inl a) = τ a) ∧ evalCNF σ (atLeastCNF xs k) = true) ↔
      k ≤ (xs.filter (fun l => evalLit τ l)).length := by
  unfold atLeastCNF
  split_ifs with hk0 hlt
  · subst hk0
    simp only [Nat.zero_le, iff_true]
    exact ⟨extendSeqCounter τ xs, fun _ => rfl, rfl⟩
  · constructor
    · rintro ⟨σ, _, hsat⟩
      simp [evalCNF, evalClause] at hsat
    · intro hle
      have hlen : (xs.filter (fun l => evalLit τ l)).length ≤ xs.length :=
        List.length_filter_le _ _
      omega
  · have hpos : 0 < xs.length := by omega
    constructor
    · rintro ⟨σ, hσ, hsat⟩
      rw [evalCNF_append, Bool.and_eq_true] at hsat
      have hcomp : σ ∘ Sum.inl = τ := funext hσ
      have hcnt := seqCounter_sound xs k σ hsat.1 (xs.length - 1) (by omega) (k - 1) (by omega)
      rw [hcomp, countPrefix_last τ xs hpos] at hcnt
      have hout : σ (.inr (xs.length - 1, k - 1)) = true := by
        simpa [evalCNF, evalClause] using hsat.2
      rw [hout] at hcnt
      have hdec := of_decide_eq_true hcnt.symm
      omega
    · intro hle
      refine ⟨extendSeqCounter τ xs, fun _ => rfl, ?_⟩
      rw [evalCNF_append, Bool.and_eq_true]
      refine ⟨seqCounter_complete xs k τ, ?_⟩
      simp only [evalCNF, evalClause, evalLit_pos, List.all_cons, List.all_nil, List.any_cons,
        List.any_nil, Bool.or_false, Bool.and_true, extendSeqCounter,
        countPrefix_last τ xs hpos, decide_eq_true_eq]
      omega

/-- Exact equisatisfiability of `atMostCNF`. -/
theorem atMostCNF_equisat {α : Type*} (xs : List (Lit α)) (k : ℕ) (τ : α → Bool) :
    (∃ σ : α ⊕ (ℕ × ℕ) → Bool, (∀ a, σ (.inl a) = τ a) ∧ evalCNF σ (atMostCNF xs k) = true) ↔
      (xs.filter (fun l => evalLit τ l)).length ≤ k := by
  unfold atMostCNF
  split_ifs with hle
  · constructor
    · intro _; exact le_trans (List.length_filter_le _ _) hle
    · intro _; exact ⟨extendSeqCounter τ xs, fun _ => rfl, rfl⟩
  · have hpos : 0 < xs.length := by omega
    constructor
    · rintro ⟨σ, hσ, hsat⟩
      rw [evalCNF_append, Bool.and_eq_true] at hsat
      have hcomp : σ ∘ Sum.inl = τ := funext hσ
      have hcnt := seqCounter_sound xs (k + 1) σ hsat.1 (xs.length - 1) (by omega) k (by omega)
      rw [hcomp, countPrefix_last τ xs hpos] at hcnt
      have hout : σ (.inr (xs.length - 1, k)) = false := by
        simpa [evalCNF, evalClause] using hsat.2
      rw [hout] at hcnt
      have hdec := of_decide_eq_false hcnt.symm
      omega
    · intro hcard
      refine ⟨extendSeqCounter τ xs, fun _ => rfl, ?_⟩
      rw [evalCNF_append, Bool.and_eq_true]
      refine ⟨seqCounter_complete xs (k + 1) τ, ?_⟩
      simp only [evalCNF, evalClause, evalLit_neg, List.all_cons, List.all_nil, List.any_cons,
        List.any_nil, Bool.or_false, Bool.and_true, Bool.not_eq_true', extendSeqCounter,
        countPrefix_last τ xs hpos, decide_eq_false_iff_not]
      omega

/-- Bipartiteness CNF on `Fin n` with `0 < n` (Ducoffe–Dumitru §5.2): one colour variable per
vertex, vertex `0` fixed to `false` (`[neg 0]`), and two clauses `[pos u, pos v]`,
`[neg u, neg v]` for each edge `(u, v)` of `G`. -/
def bipartiteCNF {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    CNF (Fin n) :=
  [.neg ⟨0, hn⟩] ::
    ((upperPairs n).filter fun p => decide (G.Adj p.1 p.2)).flatMap fun p =>
      [[.pos p.1, .pos p.2], [.neg p.1, .neg p.2]]

theorem mem_upperPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ upperPairs n ↔ p.1 < p.2 := by
  simp only [upperPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨i, j, hij, rfl⟩; exact hij
  · intro h; exact ⟨p.1, p.2, h, rfl⟩

/-- Exact equisatisfiability of `bipartiteCNF` with `CondB G` (Ducoffe–Dumitru §5.2). -/
theorem bipartiteCNF_equisat {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∃ f : Fin n → Bool, evalCNF f (bipartiteCNF hn G) = true) ↔ CondB G := by
  rw [CondB, isBipartite_iff_exists_coloring_at (⟨0, hn⟩ : Fin n)]
  refine exists_congr fun f => ?_
  simp only [bipartiteCNF, evalCNF, List.all_cons, evalClause, List.any_cons, List.any_nil,
    Bool.or_false, evalLit_neg, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_flatMap, List.mem_filter, mem_upperPairs_iff, decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  constructor
  · intro hall u v huv
    have hne : u ≠ v := huv.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hall [.pos u, .pos v] ⟨(u, v), ⟨hlt, huv⟩, by simp⟩
      have h2 := hall [.neg u, .neg v] ⟨(u, v), ⟨hlt, huv⟩, by simp⟩
      simp only [List.any_cons, List.any_nil, evalLit_pos, evalLit_neg, Bool.or_false,
        Bool.or_eq_true, Bool.not_eq_true'] at h1 h2
      cases hu : f u <;> cases hv : f v <;> simp_all
    · have h1 := hall [.pos v, .pos u] ⟨(v, u), ⟨hgt, huv.symm⟩, by simp⟩
      have h2 := hall [.neg v, .neg u] ⟨(v, u), ⟨hgt, huv.symm⟩, by simp⟩
      simp only [List.any_cons, List.any_nil, evalLit_pos, evalLit_neg, Bool.or_false,
        Bool.or_eq_true, Bool.not_eq_true'] at h1 h2
      cases hu : f u <;> cases hv : f v <;> simp_all
  · intro hcol c ⟨p, ⟨_, hadj⟩, hc⟩
    have hne := hcol p.1 p.2 hadj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      simp only [List.any_cons, List.any_nil, evalLit_pos, evalLit_neg, Bool.or_false,
        Bool.or_eq_true, Bool.not_eq_true'] <;>
      cases h1 : f p.1 <;> cases h2 : f p.2 <;> simp_all

end PropositionalCNF

/-! ### Section 5.2: Monotone graph classes and soundness of `E₀`–`E₅` -/

section EncodingSoundness

/-- A **monotone (subgraph-hereditary) graph class** on `Type 0` (Ducoffe–Dumitru §5.2–5.3):
closed under graph isomorphisms, induced subgraphs, and spanning subgraphs (`H ≤ G`). -/
structure IsMonotoneClass (𝒞 : ∀ {V : Type} [Fintype V], SimpleGraph V → Prop) : Prop where
  of_iso : ∀ {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W},
    G ≃g H → 𝒞 G → 𝒞 H
  of_induce : ∀ {V : Type} [Fintype V] {G : SimpleGraph V} (s : Set V) [Fintype s],
    𝒞 G → 𝒞 (G.induce s)
  of_le : ∀ {V : Type} [Fintype V] {G H : SimpleGraph V}, H ≤ G → 𝒞 G → 𝒞 H

/-- The class of all finite simple graphs is monotone. -/
theorem isMonotoneClass_all : IsMonotoneClass (fun _ => True) where
  of_iso _ _ := trivial
  of_induce _ _ _ := trivial
  of_le _ _ := trivial

/-- The class of bipartite graphs is monotone. -/
theorem isMonotoneClass_bipartite : IsMonotoneClass (fun G => IsBipartite G) where
  of_iso e h := CondB.of_iso e h
  of_induce _ _ := fun ⟨f, hf⟩ => ⟨fun x => f x.1, fun _ _ h => hf _ _ h⟩
  of_le hle := fun ⟨f, hf⟩ => ⟨f, fun _ _ h => hf _ _ (hle h)⟩

/-- A **minimal counterexample within a graph class `𝒞`** (minimizing `(|V|, |E|)` lexicographically
over all counterexamples in `𝒞`). -/
structure IsMinClassCounterexample (𝒞 : ∀ {V : Type} [Fintype V], SimpleGraph V → Prop)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop
    extends IsCounterexample G where
  in_class : 𝒞 G
  minimal : ∀ (k : ℕ) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj],
    𝒞 H → IsCounterexample H →
      Fintype.card V < k ∨ (Fintype.card V = k ∧ #G.edgeFinset ≤ #H.edgeFinset)

theorem IsMinClassCounterexample.le_of_counterexample
    {𝒞 : ∀ {V : Type} [Fintype V], SimpleGraph V → Prop} (h𝒞 : IsMonotoneClass 𝒞)
    {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : IsMinClassCounterexample 𝒞 G) (hH𝒞 : 𝒞 H) (hH : IsCounterexample H) :
    Fintype.card V < Fintype.card W ∨
      (Fintype.card V = Fintype.card W ∧ #G.edgeFinset ≤ #H.edgeFinset) := by
  classical
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e
  have iso : H' ≃g H := comapIso H e
  have hH' : IsCounterexample H' := hH.of_iso iso.symm
  have hH'𝒞 : 𝒞 H' := h𝒞.of_iso iso.symm hH𝒞
  have hmin := hG.minimal (Fintype.card W) H' hH'𝒞 hH'
  have hedges : #H'.edgeFinset = #H.edgeFinset := by
    have : Fintype.card H'.edgeSet = Fintype.card H.edgeSet := Fintype.card_congr iso.mapEdgeSet
    simpa only [← Set.toFinset_card, SimpleGraph.edgeFinset] using this
  rwa [hedges] at hmin

/-- Well-founded existence of a minimal counterexample inside any monotone graph class. -/
theorem exists_min_class_counterexample
    {𝒞 : ∀ {V : Type} [Fintype V], SimpleGraph V → Prop} (h𝒞 : IsMonotoneClass 𝒞)
    {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG𝒞 : 𝒞 G) (hG : IsCounterexample G) :
    ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (_ : DecidableRel H.Adj),
      k ≤ Fintype.card V ∧ IsMinClassCounterexample 𝒞 H := by
  classical
  have hex : ∃ n : ℕ, ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      𝒞 H ∧ IsCounterexample H := by
    let e := (Fintype.equivFin V).symm
    exact ⟨Fintype.card V, G.comap e, inferInstance,
      h𝒞.of_iso (comapIso G e).symm hG𝒞, hG.of_iso (comapIso G e).symm⟩
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk_le : k ≤ Fintype.card V := by
    let e := (Fintype.equivFin V).symm
    exact Nat.find_min' hex ⟨G.comap e, inferInstance,
      h𝒞.of_iso (comapIso G e).symm hG𝒞, hG.of_iso (comapIso G e).symm⟩
  have hex_m : ∃ m : ℕ, ∃ (H : SimpleGraph (Fin k)) (_ : DecidableRel H.Adj),
      𝒞 H ∧ IsCounterexample H ∧ #H.edgeFinset = m := by
    obtain ⟨H, inst, hH𝒞, hH⟩ := hk_spec
    exact ⟨#H.edgeFinset, H, inst, hH𝒞, hH, rfl⟩
  let m := Nat.find hex_m
  obtain ⟨H, inst, hH𝒞, hH, hm⟩ := Nat.find_spec hex_m
  refine ⟨k, H, inst, hk_le, ⟨hH, hH𝒞, fun k' K instK hK𝒞 hK => ?_⟩⟩
  have hle : k ≤ k' := Nat.find_min' hex ⟨K, instK, hK𝒞, hK⟩
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact Or.inl (by simpa only [Fintype.card_fin] using hlt)
  · refine Or.inr ⟨by simp, ?_⟩
    rw [hm]
    exact Nat.find_min' hex_m ⟨K, instK, hK𝒞, hK, rfl⟩

/-- **Section 3.1 in any monotone class (`R₁`).** -/
theorem IsMinClassCounterexample.condR1
    {𝒞 : ∀ {V : Type} [Fintype V], SimpleGraph V → Prop} (h𝒞 : IsMonotoneClass 𝒞)
    {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinClassCounterexample 𝒞 G) : CondR1 G := by
  classical
  intro u hu v hv huv
  let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
  have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
  have hno : ¬HasDyadicCycle G' := fun h => hG.no_dyadic (h.mono hle)
  have hdeg : ∀ w : V, 3 ≤ G'.degree w := by
    intro w
    by_cases hwu : w = u
    · subst hwu
      have hsub : G.neighborFinset w \ {v} ⊆ G'.neighborFinset w := by
        intro x hx
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hx
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨hx.1, ?_⟩
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, not_and]
        intro hmem _
        rcases Sym2.eq_iff.mp hmem with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hx.2 h2
        · exact hx.1.ne h2.symm
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((G.mem_neighborFinset _ _).mpr huv)), Finset.card_singleton,
        G.card_neighborFinset_eq_degree, G'.card_neighborFinset_eq_degree] at hcard
      have := mem_highVerts.mp hu; omega
    · by_cases hwv : w = v
      · subst hwv
        have hsub : G.neighborFinset w \ {u} ⊆ G'.neighborFinset w := by
          intro x hx
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          refine ⟨hx.1, ?_⟩
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, not_and]
          intro hmem _
          rcases Sym2.eq_iff.mp hmem with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hx.1.ne h2.symm
          · exact hx.2 h2
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          ((G.mem_neighborFinset _ _).mpr huv.symm)), Finset.card_singleton,
          G.card_neighborFinset_eq_degree, G'.card_neighborFinset_eq_degree] at hcard
        have := mem_highVerts.mp hv; omega
      · have hsub : G.neighborFinset w ⊆ G'.neighborFinset w := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset] at hx ⊢
          refine ⟨hx, ?_⟩
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, not_and]
          intro hmem _
          rcases Sym2.eq_iff.mp hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hwu rfl
          · exact hwv rfl
        have hcard := Finset.card_le_card hsub
        rw [G.card_neighborFinset_eq_degree, G'.card_neighborFinset_eq_degree] at hcard
        have := hG.min_deg w; omega
  have hedges : #G'.edgeFinset < #G.edgeFinset := by
    refine Finset.card_lt_card
      ⟨fun e he => G.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (G'.mem_edgeFinset.mp he)), ?_⟩
    intro hsub
    have hmem : s(u, v) ∈ G'.edgeFinset := hsub (G.mem_edgeFinset.mpr huv)
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hmem
    exact hmem.2 rfl
  rcases hG.le_of_counterexample h𝒞 (h𝒞.of_le hle hG.in_class) ⟨hG.nonempty, hdeg, hno⟩ with
    h | ⟨_, h⟩ <;> omega

/-- **Section 3.1 in any monotone class (`R₂`).** -/
theorem IsMinClassCounterexample.condR2
    {𝒞 : ∀ {V : Type} [Fintype V], SimpleGraph V → Prop} (h𝒞 : IsMonotoneClass 𝒞)
    {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinClassCounterexample 𝒞 G) : CondR2 G := by
  classical
  intro v _hv
  by_contra hno
  push Not at hno
  let s : Set V := {v}ᶜ
  let H : SimpleGraph s := G.induce s
  have hcard4 : 4 ≤ Fintype.card V := hG.toIsCounterexample.four_le_card
  have hcard_s : Fintype.card s = Fintype.card V - 1 := by
    have hc := Fintype.card_subtype_compl (fun x : V => x = v)
    have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
    rw [h1] at hc; exact hc
  have hne : Nonempty s := Fintype.card_pos_iff.mp (by omega)
  have hdeg : ∀ x : s, 3 ≤ H.degree x := by
    intro ⟨u, huv⟩
    have hcard : H.degree ⟨u, huv⟩ = #(G.neighborFinset u \ {v}) := by
      rw [← H.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hx),
            Finset.notMem_singleton.mpr x.2⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro w hw
        rw [Finset.mem_sdiff, Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at hw
        exact ⟨⟨w, hw.2⟩, (H.mem_neighborFinset _ _).mpr hw.1, rfl⟩
    rw [hcard]
    by_cases hadj : G.Adj v u
    · have huH : 4 ≤ G.degree u := by
        have hge := hG.min_deg u
        by_contra hlt
        exact hno u (mem_lowVerts.mpr (by omega)) hadj
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((G.mem_neighborFinset _ _).mpr hadj.symm)), Finset.card_singleton,
        G.card_neighborFinset_eq_degree]
      omega
    · have hnot : v ∉ G.neighborFinset u := fun h => hadj ((G.mem_neighborFinset _ _).mp h).symm
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot,
        G.card_neighborFinset_eq_degree]
      exact hG.min_deg u
  have hnoH : ¬HasDyadicCycle H := not_hasDyadicCycle_induce hG.no_dyadic s
  rcases hG.le_of_counterexample h𝒞 (h𝒞.of_induce s hG.in_class) ⟨hne, hdeg, hnoH⟩ with
    h | ⟨h, _⟩ <;> omega

/-- **Section 3.1 double-counting (`C₁`) from `(D) + (R₁) + (R₂)`.** Notice that Proposition 3.4
depends solely on `(D)`, `(R₁)`, and `(R₂)`, and hence holds in every monotone graph class. -/
theorem condC1_of_D_R1_R2 {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hD : CondD G) (hR1 : CondR1 G) (hR2 : CondR2 G) : CondC1 G := by
  classical
  have hadj_low : ∀ {u v : V}, u ∈ highVerts G → G.Adj u v → v ∈ lowVerts G := by
    intro u v hu huv
    rw [mem_lowVerts]
    have hge := hD v
    by_contra hne
    exact hR1 u hu v (mem_highVerts.mpr (by omega)) huv
  have h4low : ∀ u ∈ highVerts G,
      4 ≤ #(Finset.univ.filter fun v : V => G.Adj u v ∧ G.degree v = 3) := by
    intro u hu
    have hsub : G.neighborFinset u ⊆ Finset.univ.filter fun v : V => G.Adj u v ∧ G.degree v = 3 := by
      intro v hv
      have huv := (G.mem_neighborFinset _ _).mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, mem_lowVerts.mp (hadj_low hu huv)⟩
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at hle
    have := mem_highVerts.mp hu; omega
  have hle2 : ∀ v ∈ lowVerts G,
      #(Finset.univ.filter fun u : V => G.Adj v u ∧ 4 ≤ G.degree u) ≤ 2 := by
    intro v hv
    rw [card_high_nbrs_eq]
    obtain ⟨u, huL, hvu⟩ := hR2 v hv
    have hsub : G.neighborFinset v ∩ highVerts G ⊆ (G.neighborFinset v).erase u := by
      intro w hw
      rw [Finset.mem_inter] at hw
      refine Finset.mem_erase.mpr ⟨?_, hw.1⟩
      rintro rfl
      exact Finset.disjoint_left.mp disjoint_lowVerts_highVerts huL hw.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvu),
      G.card_neighborFinset_eq_degree, mem_lowVerts.mp hv] at hle
    omega
  have hdouble :
      ∑ u ∈ highVerts G, #(Finset.univ.filter fun v : V => G.Adj u v ∧ G.degree v = 3) =
        ∑ v ∈ lowVerts G, #(Finset.univ.filter fun u : V => G.Adj v u ∧ 4 ≤ G.degree u) := by
    have lhs : ∑ u ∈ highVerts G, #(Finset.univ.filter fun v : V => G.Adj u v ∧ G.degree v = 3) =
        #((highVerts G ×ˢ lowVerts G).filter fun p => G.Adj p.1 p.2) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_filter]
      symm
      calc ∑ v ∈ lowVerts G, (if G.Adj u v then 1 else 0)
          = ∑ v ∈ Finset.univ, if v ∈ lowVerts G then (if G.Adj u v then 1 else 0) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ v ∈ Finset.univ, if G.Adj u v ∧ G.degree v = 3 then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases h1 : G.Adj u v <;> by_cases h2 : G.degree v = 3 <;>
                simp [h1, h2, mem_lowVerts]
    have rhs : ∑ v ∈ lowVerts G, #(Finset.univ.filter fun u : V => G.Adj v u ∧ 4 ≤ G.degree u) =
        #((lowVerts G ×ˢ highVerts G).filter fun p => G.Adj p.1 p.2) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
      symm
      calc ∑ u ∈ highVerts G, (if G.Adj v u then 1 else 0)
          = ∑ u ∈ Finset.univ, if u ∈ highVerts G then (if G.Adj v u then 1 else 0) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ u ∈ Finset.univ, if G.Adj v u ∧ 4 ≤ G.degree u then 1 else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases h1 : G.Adj v u <;> by_cases h2 : 4 ≤ G.degree u <;>
                simp [h1, h2, mem_highVerts]
    rw [lhs, rhs]
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩, rfl⟩
  have hlo : 4 * #(highVerts G) ≤
      ∑ u ∈ highVerts G, #(Finset.univ.filter fun v : V => G.Adj u v ∧ G.degree v = 3) := by
    calc 4 * #(highVerts G) = ∑ _u ∈ highVerts G, 4 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun u hu => h4low u hu
  have hhi : ∑ v ∈ lowVerts G, #(Finset.univ.filter fun u : V => G.Adj v u ∧ 4 ≤ G.degree u) ≤
      2 * #(lowVerts G) := by
    calc _ ≤ ∑ _v ∈ lowVerts G, 2 := Finset.sum_le_sum fun v hv => hle2 v hv
      _ = 2 * #(lowVerts G) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum := card_lowVerts_add_highVerts hD
  rw [condC1_iff_three_mul]
  omega

/-- **Soundness of `E₀`:** every counterexample satisfies `E₀`. -/
theorem IsCounterexample.satE0 {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsCounterexample G) : SatE0 G := hG.min_deg

/-- **Soundness of `E₁` in any monotone class** (Ducoffe–Dumitru §5.2). -/
theorem IsMinClassCounterexample.satE1
    {𝒞 : ∀ {V : Type} [Fintype V], SimpleGraph V → Prop} (h𝒞 : IsMonotoneClass 𝒞)
    {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinClassCounterexample 𝒞 G) : SatE1 G := by
  have hR1 := hG.condR1 h𝒞
  have hR2 := hG.condR2 h𝒞
  exact ⟨hG.min_deg, hR1, hR2, condC1_of_D_R1_R2 hG.min_deg hR1 hR2⟩

/-- **Soundness of `E₁` for general minimal counterexamples.** -/
theorem IsMinCounterexample.satE1 {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) : SatE1 G :=
  ⟨hG.min_deg, fun _ hu _ hv => hG.no_high_high_adj hu hv, fun _ hv => hG.exists_low_adj_of_low hv,
    (condC1_iff_two_mul_le_three_mul_low hG.min_deg).mpr hG.two_mul_card_le_three_mul_low⟩

/-- **Soundness of `E₂` for general minimal counterexamples** (Ducoffe–Dumitru §5.2). -/
theorem IsMinCounterexample.satE2 {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) : SatE2 G := by
  refine ⟨hG.min_deg, fun _ hu _ hv => hG.no_high_high_adj hu hv,
    fun _ hv => hG.exists_low_adj_of_low hv, hG.three_mul_high_add_three_le, ?_⟩
  unfold CondC3
  by_cases h2 : 2 ≤ #(highVerts G)
  · exact hG.card_lowVertsOf_two_le h2
  · have h0 : lowVertsOf G 2 = ∅ := hG.lowVertsOf_two_eq_empty_of_high_le_one (by omega)
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _

/-- **Soundness of `E₃` for minimal bipartite counterexamples** (Ducoffe–Dumitru §5.2). -/
theorem IsMinBipartiteCounterexample.satE3 {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinClassCounterexample (fun H => IsBipartite H) G) :
    SatE3 G := by
  have hE1 := hG.satE1 isMonotoneClass_bipartite
  exact ⟨hE1.1, hE1.2.1, hE1.2.2.1, hE1.2.2.2, hG.in_class⟩

/-! #### Cubic counterexamples and soundness of `E₄`, `E₅` -/

/-- A **cubic counterexample**: a nonempty finite `3`-regular simple graph with no dyadic cycle. -/
structure IsCubicCounterexample {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop where
  nonempty : Nonempty V
  cubic : ∀ v : V, G.degree v = 3
  no_dyadic : ¬HasDyadicCycle G

theorem IsCubicCounterexample.toIsCounterexample {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsCubicCounterexample G) : IsCounterexample G :=
  ⟨hG.nonempty, fun v => by rw [hG.cubic v], hG.no_dyadic⟩

theorem IsCubicCounterexample.of_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (hG : IsCubicCounterexample G) : IsCubicCounterexample H where
  nonempty := hG.nonempty.map e
  cubic w := by have := hG.cubic (e.symm w); rwa [e.symm.degree_eq w] at this
  no_dyadic := by rw [← hasDyadicCycle_iff_of_iso e]; exact hG.no_dyadic

/-- Every cubic graph has even order (handshaking lemma). -/
theorem IsCubicCounterexample.even_card {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsCubicCounterexample G) : Even (Fintype.card V) := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    rw [Finset.sum_congr rfl fun v _ => hG.cubic v, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  rw [h3] at hsum
  exact ⟨#G.edgeFinset - Fintype.card V, by omega⟩

/-- A **minimal cubic counterexample** (minimizing vertex order among all cubic counterexamples). -/
structure IsMinCubicCounterexample {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop extends IsCubicCounterexample G where
  minimal : ∀ (k : ℕ) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj],
    IsCubicCounterexample H → Fintype.card V ≤ k

theorem exists_min_cubic_counterexample {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsCubicCounterexample G) :
    ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (_ : DecidableRel H.Adj),
      k ≤ Fintype.card V ∧ IsMinCubicCounterexample H := by
  classical
  have hex : ∃ n : ℕ, ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsCubicCounterexample H := by
    let e := (Fintype.equivFin V).symm
    exact ⟨Fintype.card V, G.comap e, inferInstance, hG.of_iso (comapIso G e).symm⟩
  let k := Nat.find hex
  obtain ⟨H, inst, hH⟩ := Nat.find_spec hex
  have hk_le : k ≤ Fintype.card V := by
    let e := (Fintype.equivFin V).symm
    exact Nat.find_min' hex ⟨G.comap e, inferInstance, hG.of_iso (comapIso G e).symm⟩
  refine ⟨k, H, inst, hk_le, ⟨hH, fun k' K instK hK => ?_⟩⟩
  have hle : k ≤ k' := Nat.find_min' hex ⟨K, instK, hK⟩
  simpa only [Fintype.card_fin] using hle

/-- **Soundness of `E₄`:** every cubic counterexample satisfies `E₄`. -/
theorem IsCubicCounterexample.satE4 {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsCubicCounterexample G) : SatE4 G := hG.cubic

/-- **Connectedness of a minimal cubic counterexample (Ducoffe–Dumitru §5.2):** a disconnected
cubic counterexample has a connected component that is a cubic counterexample of strictly smaller
order. -/
theorem IsMinCubicCounterexample.connected {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCubicCounterexample G) : G.Connected := by
  classical
  by_contra hnc
  have hnp : ¬G.Preconnected := fun hp => hnc { preconnected := hp, nonempty := hG.nonempty }
  unfold SimpleGraph.Preconnected at hnp
  push Not at hnp
  obtain ⟨a, b, hab⟩ := hnp
  let C : Set V := {w : V | G.Reachable a w}
  let H : SimpleGraph C := G.induce C
  have hne : Nonempty C := ⟨⟨a, SimpleGraph.Reachable.refl a⟩⟩
  have hcubic : ∀ x : C, H.degree x = 3 := by
    intro ⟨u, hu⟩
    rw [← H.card_neighborFinset_eq_degree, ← hG.cubic u, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy)
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro w hw
      have huw : G.Adj u w := (G.mem_neighborFinset _ _).mp hw
      exact ⟨⟨w, hu.trans huw.reachable⟩, (H.mem_neighborFinset _ _).mpr huw, rfl⟩
  have hno : ¬HasDyadicCycle H := not_hasDyadicCycle_induce hG.no_dyadic C
  have hlt : Fintype.card C < Fintype.card V := by
    have hsub : C.toFinset ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => hab (by
          have hb : b ∈ C.toFinset := h ▸ Finset.mem_univ b
          have hbC : b ∈ C := Set.mem_toFinset.mp hb
          exact hbC)⟩
    have hcardC : Fintype.card C = #C.toFinset := (Set.toFinset_card C).symm
    rw [hcardC, ← Finset.card_univ]
    exact Finset.card_lt_card hsub
  let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let H' : SimpleGraph (Fin (Fintype.card C)) := H.comap e
  have hH' : IsCubicCounterexample H' :=
    (IsCubicCounterexample.mk hne hcubic hno).of_iso (comapIso H e).symm
  have hmin := hG.minimal (Fintype.card C) H' hH'
  omega

/-- **Soundness of `E₅`:** every minimal cubic counterexample satisfies `E₅ = (K), (N)`. -/
theorem IsMinCubicCounterexample.satE5 {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCubicCounterexample G) : SatE5 G :=
  ⟨hG.cubic, hG.connected⟩

end EncodingSoundness

/-! ### Section 5.3: Coverage (Proof of Theorem 5.1) -/

section Coverage

/-- **Theorem 5.1(2) statement (bipartite graphs, `n ≤ 66`).** -/
def BipartiteErdosGyarfasOrder66 : Prop :=
  ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsBipartite G → (∀ v : V, 3 ≤ G.degree v) → Fintype.card V ≤ 66 → HasDyadicCycle G

/-- **Section 5.3 coverage for Theorem 5.1(1) (parametric in the small-order lower bound `lo`).**
Given no minimal counterexample of order `≤ lo`, SMS zero-counts with `E₀` on `lo + 1 .. 30`, and
SMS zero-counts with `E₁` or `E₂` on `31 .. 40` (matching Ducoffe–Dumitru Table 1 with `lo = 17`),
every graph of order `≤ 40` and minimum degree `≥ 3` contains a dyadic cycle. -/
theorem theorem51_part1_of_sms_from (lo : ℕ)
    (hLow : ∀ n, n ≤ lo →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ¬IsMinCounterexample G)
    (hE0 : ∀ n, lo < n → n ≤ 30 → SMSRefuted n (fun G _ => SatE0 G))
    (hE12 : ∀ n, 31 ≤ n → n ≤ 40 →
      SMSRefuted n (fun G _ => SatE1 G) ∨ SMSRefuted n (fun G _ => SatE2 G)) :
    DucoffeDumitruOrder40.{u} := by
  intro V _ _ G _ hmin hle
  by_contra hno
  obtain ⟨k, H, _, hk_le, hH⟩ := exists_min_counterexample ⟨‹Nonempty V›, hmin, hno⟩
  have hk40 : k ≤ 40 := le_trans hk_le hle
  by_cases hlo : k ≤ lo
  · exact hLow k hlo H hH
  · by_cases h30 : k ≤ 30
    · exact sms_complete (fun _ _ _ _ e h => h.of_iso e)
        (hE0 k (by omega) h30) H hH.toIsCounterexample.satE0 hH.no_dyadic
    · rcases hE12 k (by omega) hk40 with h1 | h2
      · exact sms_complete (fun _ _ _ _ e h => h.of_iso e) h1 H hH.satE1 hH.no_dyadic
      · exact sms_complete (fun _ _ _ _ e h => h.of_iso e) h2 H hH.satE2 hH.no_dyadic

/-- **Section 5.3 coverage for Theorem 5.1(1) using `E₂` alone above `lo`.** -/
theorem ducoffeDumitruOrder40_of_sms_E2 (lo : ℕ)
    (hLow : ∀ n, n ≤ lo →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ¬IsMinCounterexample G)
    (hE2 : ∀ n, lo < n → n ≤ 40 → SMSRefuted n (fun G _ => SatE2 G)) :
    DucoffeDumitruOrder40.{u} := by
  intro V _ _ G _ hmin hle
  by_contra hno
  obtain ⟨k, H, _, hk_le, hH⟩ := exists_min_counterexample ⟨‹Nonempty V›, hmin, hno⟩
  have hk40 : k ≤ 40 := le_trans hk_le hle
  by_cases hlo : k ≤ lo
  · exact hLow k hlo H hH
  · exact sms_complete (fun _ _ _ _ e h => h.of_iso e)
      (hE2 k (by omega) hk40) H hH.satE2 hH.no_dyadic

/-- **Section 5.3 coverage for Theorem 5.1(2) (bipartite graphs, `n ≤ 66`).** From Part (1)
(`DucoffeDumitruOrder40`) and SMS zero-counts with `E₃` on orders `41 .. 66` (Table 2), every
bipartite graph of order `≤ 66` and minimum degree `≥ 3` contains a dyadic cycle. -/
theorem theorem51_part2_of_sms
    (hPart1 : DucoffeDumitruOrder40.{0})
    (hE3 : ∀ n, 41 ≤ n → n ≤ 66 → SMSRefuted n (fun G _ => SatE3 G)) :
    BipartiteErdosGyarfasOrder66.{u} := by
  classical
  intro V _ _ G _ hbip hmin hle
  by_contra hno
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  have iso : G₀ ≃g G := comapIso G e
  have hG₀_bip : IsBipartite G₀ := CondB.of_iso iso.symm hbip
  have hG₀_ce : IsCounterexample G₀ := (IsCounterexample.mk ‹Nonempty V› hmin hno).of_iso iso.symm
  obtain ⟨k, H, _, hk_le, hH⟩ :=
    exists_min_class_counterexample isMonotoneClass_bipartite hG₀_bip hG₀_ce
  have hk66 : k ≤ 66 := by
    rw [Fintype.card_fin] at hk_le
    exact le_trans hk_le hle
  by_cases h40 : k ≤ 40
  · exact hH.no_dyadic (@hPart1 (Fin k) _ hH.nonempty H _ hH.min_deg (by simpa using h40))
  · exact sms_complete (fun _ _ _ _ e' h => h.of_iso e')
      (hE3 k (by omega) hk66) H (IsMinBipartiteCounterexample.satE3 hH) hH.no_dyadic

/-- **Section 5.3 coverage for Theorem 5.1(3) (cubic graphs, `n ≤ 48`).** From Part (1)
(`DucoffeDumitruOrder40`) and SMS zero-counts with `E₄` or `E₅` on even orders `42, 44, 46, 48`
(Table 3), every cubic graph of order `≤ 48` contains a dyadic cycle. -/
theorem theorem51_part3_of_sms
    (hPart1 : DucoffeDumitruOrder40.{0})
    (hE45 : ∀ n, Even n → 42 ≤ n → n ≤ 48 →
      SMSRefuted n (fun G _ => SatE4 G) ∨ SMSRefuted n (fun G _ => SatE5 G)) :
    DucoffeDumitruCubic48.{u} := by
  intro V _ _ G _ hcubic hle
  by_contra hno
  obtain ⟨k, H, _, hk_le, hH⟩ :=
    exists_min_cubic_counterexample ⟨‹Nonempty V›, hcubic, hno⟩
  have hk48 : k ≤ 48 := le_trans hk_le hle
  by_cases h40 : k ≤ 40
  · exact hH.no_dyadic
      (@hPart1 (Fin k) _ hH.nonempty H _ (fun v => by rw [hH.cubic v]) (by simpa using h40))
  · have heven : Even k := by simpa using hH.toIsCubicCounterexample.even_card
    have hk42 : 42 ≤ k := by
      obtain ⟨m, hm⟩ := heven; omega
    rcases hE45 k heven hk42 hk48 with h4 | h5
    · exact sms_complete (fun _ _ _ _ e h => h.of_iso e)
        h4 H hH.toIsCubicCounterexample.satE4 hH.no_dyadic
    · exact sms_complete (fun _ _ _ _ e h => h.of_iso e)
        h5 H hH.satE5 hH.no_dyadic

end Coverage

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru
