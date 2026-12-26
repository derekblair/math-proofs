# Statements at the release pins

The [claim table](RELEASE-PACKET.md#declaration-index) uses the keys below. Each link fixes the file and starting line. These are source headers without proof terms. Definitions specifying the profile and proximity are included in full. For #177 the section variables and inclusion line bind only the upper theorem. The attainment theorem starts in a new section. For the isomorphism the implicit `k` comes from the surrounding namespace. Files on different pins have separate environments.

## T01

**C8 profile** · #157 · namespace `C8Profile`

[`lean/MathProofs/C8StrongClique/Final.lean`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Final.lean) at `da5b02b57332d8bb6ef0ba17f49e68acb5c378a1`

[`exact_profile`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Final.lean#L73), [`upper`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Final.lean#L62), [`six_exceeds_formula`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Final.lean#L78)

```lean
theorem exact_profile (d : ℕ) : IsGreatest (sizes d) (target d)

theorem upper {V : Type} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}
    (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G) (cap : ∀ v, G.degree v ≤ d) :
    H.edgeFinset.card ≤ target d

theorem six_exceeds_formula : ∃ n ∈ sizes 6, 7 * 6 - 21 < n
```

## T02

**C8 domain** · #157 · namespace `C8Profile`

[`lean/MathProofs/C8StrongClique/Profile.lean`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Profile.lean) at `da5b02b57332d8bb6ef0ba17f49e68acb5c378a1`

[`target`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Profile.lean#L16), [`sizes`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Profile.lean#L35), [`Free`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Profile.lean#L32), [`tail_eq`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Profile.lean#L27)

```lean
def target (d : ℕ) : ℕ :=
  match d with
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 10
  | 4 => 14
  | 5 => 19
  | 6 => 23
  | n+7 => 7 * (n+7) - 21

def sizes (d : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
    H ≤ G ∧ StrongEdges G H ∧ Free G ∧ (∀ v, G.degree v ≤ d) ∧ H.edgeFinset.card = n}

def Free {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8

theorem tail_eq {d : ℕ} (h : 7 ≤ d) : target d = 7*d-21
```

## T03

**C8 proximity** · #157 · namespace `C8Skeleton`

[`lean/MathProofs/C8StrongClique/Profile.lean`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Profile.lean) at `da5b02b57332d8bb6ef0ba17f49e68acb5c378a1`

[`StrongEdges`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Profile.lean#L5)

```lean
def StrongEdges {V : Type*} (G H : SimpleGraph V) : Prop :=
  ∀ ⦃x y u v : V⦄, H.Adj x y → H.Adj u v →
    x = u ∨ x = v ∨ y = u ∨ y = v ∨ G.Adj x u ∨ G.Adj x v ∨ G.Adj y u ∨ G.Adj y v
```

## T04

**C8 attainment** · #157 · namespace `C8Profile`

[`lean/MathProofs/C8StrongClique/Small.lean`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Small.lean) at `da5b02b57332d8bb6ef0ba17f49e68acb5c378a1`

[`attained`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Small.lean#L107)

```lean
theorem attained (d : ℕ) : target d ∈ sizes d
```

## T05

**C8 example** · #157 · namespace `C8Deg6Witness`

[`lean/MathProofs/C8StrongClique/C8DegreeSixWitness.lean`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/C8DegreeSixWitness.lean) at `da5b02b57332d8bb6ef0ba17f49e68acb5c378a1`

[`cap`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/C8DegreeSixWitness.lean#L23), [`exact_at`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/C8DegreeSixWitness.lean#L24), [`card`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/C8DegreeSixWitness.lean#L25), [`strong_edges`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/C8DegreeSixWitness.lean#L26), [`c8_free`](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/C8DegreeSixWitness.lean#L54)

```lean
theorem cap : ∀ v, G.degree v ≤ 6

theorem exact_at : G.degree (0 : Fin 13) = 6

theorem card : G.edgeFinset.card = 23

theorem strong_edges : ∀ a b c d : Fin 13, G.Adj a b → G.Adj c d →
    a = c ∨ a = d ∨ b = c ∨ b = d ∨
    G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

theorem c8_free : ¬ ∃ v : Fin 13, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8
```

## T06

**D · exact excess** · #185 · namespace `STRC6`

[`research/dossiers/strong-clique-c2k-free-delta-2k-2-Fk/lean/FkBridge.lean`](https://github.com/derekblair/math-proofs/blob/9ab489ab73a57509dbcb0bba3cbeef01f373c80a/research/dossiers/strong-clique-c2k-free-delta-2k-2-Fk/lean/FkBridge.lean) at `9ab489ab73a57509dbcb0bba3cbeef01f373c80a`

[`fk_conj7_gap_mathlib`](https://github.com/derekblair/math-proofs/blob/9ab489ab73a57509dbcb0bba3cbeef01f373c80a/research/dossiers/strong-clique-c2k-free-delta-2k-2-Fk/lean/FkBridge.lean#L340)

```lean
theorem fk_conj7_gap_mathlib {k : ℕ} (hk : 3 ≤ k) :
    ∃ (G : SimpleGraph (Fin (5 * k - 7))) (_ : DecidableRel G.Adj)
      (C : Finset (Sym2 (Fin (5 * k - 7)))),
      G.maxDegree = 2 * k - 2 ∧
      (¬ ∃ (u : Fin (5 * k - 7)) (p : G.Walk u u), p.IsCycle ∧ 2 * k ≤ p.length) ∧
      (¬ ∃ (u : Fin (5 * k - 7)) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k) ∧
      (∀ e, e ∈ C ↔ e ∈ G.edgeSet) ∧
      IsStrongCliqueMathlib G C (2 * k ^ 2 - 2 * k - 1) ∧
      C.card = 2 * k ^ 2 - 2 * k - 1 ∧
      (2 * k - 1) * ((2 * k - 2) - k + 1) + (k - 2) = C.card ∧
      (2 * k ^ 2 - 3 * k + 2) + (k - 3) = C.card ∧
      (2 * k - 1) * ((2 * k - 2) - k + 1) < C.card
```

## T07

**D · one chord** · #171 · namespace `OneChordFamily`

[`research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean`](https://github.com/derekblair/math-proofs/blob/d07694461fc06a40e417fdf09cc62a88ad5baa9c/research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean) at `d07694461fc06a40e417fdf09cc62a88ad5baa9c`

[`boundary_counterexample`](https://github.com/derekblair/math-proofs/blob/d07694461fc06a40e417fdf09cc62a88ad5baa9c/research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean#L370), [`card_edges`](https://github.com/derekblair/math-proofs/blob/d07694461fc06a40e417fdf09cc62a88ad5baa9c/research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean#L209)

```lean
theorem boundary_counterexample (k : ℕ) (hk : 3 ≤ k) :
    ∃ (d : ℕ) (hd : 2 ≤ d), d = 2*k-2 ∧
      (∀ v, (graph k d hd).degree v ≤ d) ∧
      (∃ v, (graph k d hd).degree v = d) ∧
      (¬ ∃ x : Vert k d, ∃ p : (graph k d hd).Walk x x, p.IsCycle ∧ p.length=2*k) ∧
      (∀ a b c e : Vert k d, (graph k d hd).Adj a b → (graph k d hd).Adj c e →
        a=c ∨ a=e ∨ b=c ∨ b=e ∨ (graph k d hd).Adj a c ∨
        (graph k d hd).Adj a e ∨ (graph k d hd).Adj b c ∨ (graph k d hd).Adj b e) ∧
      (2*k-1)*(d-k+1) < (graph k d hd).edgeFinset.card

theorem card_edges {k d : ℕ} (hd : 2 ≤ d) :
    d*(k-1)+1+2*(d-k) ≤ (graph k d hd).edgeFinset.card
```

## T08

**D · identification** · #411 · namespace `BoundaryIso`

[`research/dossiers/even-cycle-strong-clique/BoundaryIso.lean`](https://github.com/derekblair/math-proofs/blob/335ac12848b89d4312b9e6ede108da8ab6497860/research/dossiers/even-cycle-strong-clique/BoundaryIso.lean) at `335ac12848b89d4312b9e6ede108da8ab6497860`

[`iso`](https://github.com/derekblair/math-proofs/blob/335ac12848b89d4312b9e6ede108da8ab6497860/research/dossiers/even-cycle-strong-clique/BoundaryIso.lean#L47)

```lean
variable {k : ℕ}

noncomputable def iso (hk : 3 ≤ k) :
    graph k (2*k-2) (by omega) ≃g STRC6.Fk k
```

## T09

**D · earlier +1** · #148 · namespace `STRC6`

[`research/dossiers/strong-clique-c2k-free-delta-2k-2/lean/GkBridge.lean`](https://github.com/derekblair/math-proofs/blob/f11e351d4c33063b288ae31b13aa1549c1d0bcd4/research/dossiers/strong-clique-c2k-free-delta-2k-2/lean/GkBridge.lean) at `f11e351d4c33063b288ae31b13aa1549c1d0bcd4`

[`conj7_false_mathlib`](https://github.com/derekblair/math-proofs/blob/f11e351d4c33063b288ae31b13aa1549c1d0bcd4/research/dossiers/strong-clique-c2k-free-delta-2k-2/lean/GkBridge.lean#L316), [`IsStrongCliqueMathlib`](https://github.com/derekblair/math-proofs/blob/f11e351d4c33063b288ae31b13aa1549c1d0bcd4/research/dossiers/strong-clique-c2k-free-delta-2k-2/lean/GkBridge.lean#L145), [`gk_maxDegree_eq`](https://github.com/derekblair/math-proofs/blob/f11e351d4c33063b288ae31b13aa1549c1d0bcd4/research/dossiers/strong-clique-c2k-free-delta-2k-2/lean/GkBridge.lean#L61)

```lean
theorem conj7_false_mathlib {k : ℕ} (gk : 3 ≤ k) :
    ∃ (G : SimpleGraph (Fin (4 * k - 4))) (_ : DecidableRel G.Adj)
      (C : Finset (Sym2 (Fin (4 * k - 4)))),
      G.maxDegree = 2 * k - 2 ∧
      (¬ ∃ (u : Fin (4 * k - 4)) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k) ∧
      IsStrongCliqueMathlib G C (2 * k ^ 2 - 3 * k + 2) ∧
      (2 * k - 1) * ((2 * k - 2) - k + 1) < C.card

def IsStrongCliqueMathlib {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) (T : ℕ) : Prop :=
  T ≤ C.card ∧
  (∀ e ∈ C, e ∈ G.edgeSet) ∧
  (∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C),
    ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)

theorem gk_maxDegree_eq {k : ℕ} (gk : 3 ≤ k) : (Gk k).maxDegree = 2 * k - 2
```

## T10

**D · count and cycles** · #148 · namespace `STRC6`

[`research/dossiers/strong-clique-c2k-free-delta-2k-2/lean/GkDisproof.lean`](https://github.com/derekblair/math-proofs/blob/f11e351d4c33063b288ae31b13aa1549c1d0bcd4/research/dossiers/strong-clique-c2k-free-delta-2k-2/lean/GkDisproof.lean) at `f11e351d4c33063b288ae31b13aa1549c1d0bcd4`

[`gk_refutes_conj7`](https://github.com/derekblair/math-proofs/blob/f11e351d4c33063b288ae31b13aa1549c1d0bcd4/research/dossiers/strong-clique-c2k-free-delta-2k-2/lean/GkDisproof.lean#L1238), [`gk_strongClique`](https://github.com/derekblair/math-proofs/blob/f11e351d4c33063b288ae31b13aa1549c1d0bcd4/research/dossiers/strong-clique-c2k-free-delta-2k-2/lean/GkDisproof.lean#L1043), [`gk_cge_free`](https://github.com/derekblair/math-proofs/blob/f11e351d4c33063b288ae31b13aa1549c1d0bcd4/research/dossiers/strong-clique-c2k-free-delta-2k-2/lean/GkDisproof.lean#L1108)

```lean
theorem gk_refutes_conj7 {k : ℕ} (gk : 3 ≤ k) :
    (gkEdges k).card = 2 * k ^ 2 - 3 * k + 2 ∧
    (2 * k - 1) * ((2 * k - 2) - k + 1) = 2 * k ^ 2 - 3 * k + 1 ∧
    (2 * k - 1) * ((2 * k - 2) - k + 1) < (gkEdges k).card

theorem gk_strongClique {k : ℕ} (gk : 3 ≤ k) :
    IsStrongClique (Gk k) (gkEdges k) (2 * k ^ 2 - 3 * k + 2)

theorem gk_cge_free {k L : ℕ} (gk : 3 ≤ k) (hL : 2 * k ≤ L) : CycleFree (Gk k) L
```

## T11

**A · threshold** · #226 · namespace `KGLow`

[`research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Staircase_Arith.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Staircase_Arith.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`threshR1`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Staircase_Arith.lean#L26)

```lean
def threshR1 (k : Nat) : Nat :=
  if k ≤ 9 then 4 * k - 2 else 22 * k / 5 - 4
```

## T12

**A · upper bound** · #226 · namespace `KGLow`

[`research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Main.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Main.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c2kfree_strongClique_le`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Main.lean#L28)

```lean
theorem c2kfree_strongClique_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1)
```

## T13

**A · attainment** · #226 · namespace `KGLow`

[`research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Sanity_HairyK.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Sanity_HairyK.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`hairyKDelta_sharp`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Sanity_HairyK.lean#L183), [`hairyKDelta_attains_theoremR1`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Sanity_HairyK.lean#L296)

```lean
theorem hairyKDelta_sharp (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ) :
    (hairyKDelta k Δ).maxDegree = Δ ∧
    (¬ ∃ (u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) (p : (hairyKDelta k Δ).Walk u u),
      p.IsCycle ∧ p.length = 2 * k) ∧
    (∀ e ∈ (hairyKDelta k Δ).edgeFinset, e ∈ (hairyKDelta k Δ).edgeSet) ∧
    (∀ e₁ ∈ (hairyKDelta k Δ).edgeFinset, ∀ e₂ ∈ (hairyKDelta k Δ).edgeFinset,
      ∀ (he₁ : e₁ ∈ (hairyKDelta k Δ).edgeSet) (he₂ : e₂ ∈ (hairyKDelta k Δ).edgeSet),
      (hairyKDelta k Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
    (hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1)

theorem hairyKDelta_attains_theoremR1 (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ) :
    (hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) ∧
    (hairyKDelta k Δ).edgeFinset.card ≤ (2 * k - 1) * ((hairyKDelta k Δ).maxDegree - k + 1)
```

## T14

**A · structure** · #226 · namespace `KGLow`

[`research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/StabilityUnique.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/StabilityUnique.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c2kfree_strongClique_stability`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/StabilityUnique.lean#L161), [`c2kfree_strongClique_unique_extremal`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/StabilityUnique.lean#L182)

```lean
theorem c2kfree_strongClique_stability
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k + 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hbig : (2 * k - 2) * Δ - (2 * k - 1) * (k - 1) + (threshR1 k + 1) ≤ C.card) :
    ∃ U : Finset V, U.card = 2 * k - 1 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - (2 * k - 2))

theorem c2kfree_strongClique_unique_extremal
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k + 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = (2 * k - 1) * (Δ - k + 1)) :
    Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g
      hairyKDelta k Δ)
```

## T15

**A · Woodall** · #226 · namespace `KGLow`

[`research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Woodall_Thm4.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Woodall_Thm4.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`woodall_thm4_cycles`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Woodall_Thm4.lean#L288)

```lean
theorem woodall_thm4_cycles {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj]
    (hn : 3 ≤ Fintype.card W)
    (he : Fintype.card W * Fintype.card W / 4 < F.edgeFinset.card)
    {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hℓ_hi : ℓ ≤ (Fintype.card W + 3) / 2) :
    ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = ℓ
```

## T16

**A · predecessor** · #220 · namespace `KGen`

[`research/dossiers/strong-clique-c2k-free-general-k-lean/lean/KGen/Main.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-lean/lean/KGen/Main.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c2kfree_strongClique_le`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-lean/lean/KGen/Main.lean#L24)

```lean
theorem c2kfree_strongClique_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1)
```

## T17

**B · d ≥ 11** · #204 · namespace `LD3`

[`research/dossiers/strong-clique-c6-free-large-delta-k3-lean/lean/LD3/Main.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-large-delta-k3-lean/lean/LD3/Main.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c6free_strongClique_le`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-large-delta-k3-lean/lean/LD3/Main.lean#L53)

```lean
theorem c6free_strongClique_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 11 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10
```

## T18

**B · d ≥ 10** · #208 · namespace `LD10`

[`research/dossiers/strong-clique-c6-free-delta10-k3-lean/lean/LD10/Main.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta10-k3-lean/lean/LD10/Main.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c6free_strongClique_le_d10`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta10-k3-lean/lean/LD10/Main.lean#L53)

```lean
theorem c6free_strongClique_le_d10 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 10 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10
```

## T19

**B · d ≥ 8** · #281 · namespace `LD8`

[`research/dossiers/strong-clique-c6-free-delta8-k3-lean/lean/LD8/Main.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta8-k3-lean/lean/LD8/Main.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c6free_strongClique_le_d8`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta8-k3-lean/lean/LD8/Main.lean#L43)

```lean
theorem c6free_strongClique_le_d8 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : 8 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC6_raw : ¬∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10
```

## T20

**B · d ≥ 7** · #214 · namespace `LD7`

[`research/dossiers/strong-clique-c6-free-delta7-k3-lean/lean/LD7/Main.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta7-k3-lean/lean/LD7/Main.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c6free_strongClique_le_d7`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta7-k3-lean/lean/LD7/Main.lean#L46)

```lean
theorem c6free_strongClique_le_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : 7 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC6_raw : ¬∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10
```

## T21

**B · d ≥ 5** · #177 · namespace `C6Skeleton`

[`research/dossiers/c6-strong-clique/C6Sharp.lean`](https://github.com/derekblair/math-proofs/blob/cde0700bbc61b4a6f5a598285bbd78178ca46348/research/dossiers/c6-strong-clique/C6Sharp.lean) at `cde0700bbc61b4a6f5a598285bbd78178ca46348`

[`StrongEdges`](https://github.com/derekblair/math-proofs/blob/cde0700bbc61b4a6f5a598285bbd78178ca46348/research/dossiers/c6-strong-clique/C6Sharp.lean#L651), [`strong_clique_c6_upper`](https://github.com/derekblair/math-proofs/blob/cde0700bbc61b4a6f5a598285bbd78178ca46348/research/dossiers/c6-strong-clique/C6Sharp.lean#L6318), [`strong_clique_c6_attains`](https://github.com/derekblair/math-proofs/blob/cde0700bbc61b4a6f5a598285bbd78178ca46348/research/dossiers/c6-strong-clique/C6Sharp.lean#L6493)

```lean
def StrongEdges {V : Type*} (G H : SimpleGraph V) : Prop :=
  ∀ ⦃x y u v : V⦄, H.Adj x y → H.Adj u v →
    x = u ∨ x = v ∨ y = u ∨ y = v ∨ G.Adj x u ∨ G.Adj x v ∨ G.Adj y u ∨ G.Adj y v

variable {V : Type} [Fintype V] [DecidableEq V]
  (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
  (sub : H ≤ G) (strong : StrongEdges G H)
  (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
include sub strong free

theorem strong_clique_c6_upper (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) :
    H.edgeFinset.card ≤ 5*Δ-10

theorem strong_clique_c6_attains (Δ : ℕ) (lo : 5 ≤ Δ) :
    let G := C6HairyFiveWitness.graph (Δ-4)
    (∀ v, G.degree v ≤ Δ) ∧
    (¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) ∧
    StrongEdges G G ∧ G.edgeFinset.card = 5*Δ-10
```

## T22

**B · conditional cap 4** · #151 · namespace `Erdos149`

[`research/dossiers/strong-clique-c6-free-delta4/lean/SoundnessC6.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta4/lean/SoundnessC6.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c6free_strong_clique_bound_deg4_mathlib`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta4/lean/SoundnessC6.lean#L209)

```lean
theorem c6free_strong_clique_bound_deg4_mathlib
    (hUNSAT : ∀ p ∈ cutsD4List, ∀ σ : ℕ → Bool,
      evalCNF σ (cnfC6 p.1 p.2.1 4 12 p.2.2) = false)
    {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 4)
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 11
```

## T23

**B · conditional cap 5** · #152 · namespace `Erdos149`

[`research/dossiers/strong-clique-c6-free-delta5/lean/d5_batch/SoundnessC6_D5.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta5/lean/d5_batch/SoundnessC6_D5.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c6free_strong_clique_bound_deg5_mathlib`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta5/lean/d5_batch/SoundnessC6_D5.lean#L101), [`hairyK5_sharpness`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta5/lean/d5_batch/SoundnessC6_D5.lean#L119)

```lean
theorem c6free_strong_clique_bound_deg5_mathlib
    (hUNSAT : ∀ p ∈ leavesD5List, ∀ σ : ℕ → Bool, evalCNF σ (cnfD5 p) = false)
    {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 5)
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 15

theorem hairyK5_sharpness :
    hairyK5Edges.card = 15 ∧
    hairyK5.maxDegree ≤ 5 ∧
    STRC6.IsStrongCliqueMathlib hairyK5 hairyK5Edges 15 ∧
    ¬ ∃ (u : Fin 10) (p : hairyK5.Walk u u), p.IsCycle ∧ p.length = 6
```

## T24

**B · conditional cap 6** · #217 · namespace `D6`

[`research/dossiers/strong-clique-c6-free-delta6-k3-sat-lean/lean/D6/SoundnessC6_D6_Mathlib.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta6-k3-sat-lean/lean/D6/SoundnessC6_D6_Mathlib.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c6free_strong_clique_bound_deg6_mathlib`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta6-k3-sat-lean/lean/D6/SoundnessC6_D6_Mathlib.lean#L145), [`hairyK5_d6_sharpness`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta6-k3-sat-lean/lean/D6/SoundnessC6_D6_Mathlib.lean#L174)

```lean
theorem c6free_strong_clique_bound_deg6_mathlib
    (hUNSAT : ∀ leaf ∈ leavesD6List, ∀ σ : ℕ → Bool, evalCNF σ (cnfD6 leaf) = false)
    {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 6)
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 20

theorem hairyK5_d6_sharpness :
    ∃ (G : SimpleGraph (Fin 15)) (_ : DecidableRel G.Adj) (C : Finset (Sym2 (Fin 15))),
      G.maxDegree ≤ 6 ∧
      (¬ ∃ (u : Fin 15) (p : G.Walk u u), p.IsCycle ∧ p.length = 6) ∧
      C.card = 20 ∧
      (∀ e ∈ C, e ∈ G.edgeSet) ∧
      (∀ (e₁ : Sym2 (Fin 15)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin 15)) (_h₂ : e₂ ∈ C)
        (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
        G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
```

## T25

**C · d ≥ 14** · #226 · namespace `KGLow`

[`research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/K4_KST_N15.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/K4_KST_N15.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c8free_strongClique_le_d14`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/K4_KST_N15.lean#L265)

```lean
theorem c8free_strongClique_le_d14
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 14 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3)
```

## T26

**C · d ≥ 13** · #237 · namespace `K4D13`

[`research/dossiers/strong-clique-c8-free-delta13-k4-lean/lean/K4D13/Main.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c8-free-delta13-k4-lean/lean/K4D13/Main.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c8free_strongClique_le_d13`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c8-free-delta13-k4-lean/lean/K4D13/Main.lean#L22)

```lean
theorem c8free_strongClique_le_d13
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3)
```

## T27

**C · d ≥ 12** · #244 · namespace `K4D12`

[`research/dossiers/strong-clique-c8-free-delta12-k4-lean/lean/K4D12/Main.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c8-free-delta12-k4-lean/lean/K4D12/Main.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c8free_strongClique_le_d12`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c8-free-delta12-k4-lean/lean/K4D12/Main.lean#L23)

```lean
theorem c8free_strongClique_le_d12
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 12 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3)
```

## T28

**C · d ≥ 11** · #265 · namespace `K4D11`

[`research/dossiers/strong-clique-c8-free-delta11-k4-lean/lean/K4D11/Main_D11.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c8-free-delta11-k4-lean/lean/K4D11/Main_D11.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`c8free_strongClique_le_d11`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c8-free-delta11-k4-lean/lean/K4D11/Main_D11.lean#L31)

```lean
theorem c8free_strongClique_le_d11
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 11 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3)
```

## T29

**C · 56 edges** · #265 · namespace `K4D11`

[`research/dossiers/strong-clique-c8-free-delta11-k4-lean/lean/K4D11/Sanity_D11.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c8-free-delta11-k4-lean/lean/K4D11/Sanity_D11.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`boundary_k4_d11`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c8-free-delta11-k4-lean/lean/K4D11/Sanity_D11.lean#L39)

```lean
theorem boundary_k4_d11 :
    (hairyKDelta 4 11).edgeFinset.card = 56 ∧
    (hairyKDelta 4 11).maxDegree = 11 ∧
    (hairyKDelta 4 11).edgeFinset.card ≤ 7 * ((hairyKDelta 4 11).maxDegree - 3)
```

## T30

**E · matching** · #188 · namespace `CCKP43`

[`research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Claim46_Main.lean`](https://github.com/derekblair/math-proofs/blob/f0715f80022a1b7f1f23576da502c88ca5fb6db6/research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Claim46_Main.lean) at `f0715f80022a1b7f1f23576da502c88ca5fb6db6`

[`cckp_lemma43`](https://github.com/derekblair/math-proofs/blob/f0715f80022a1b7f1f23576da502c88ca5fb6db6/research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Claim46_Main.lean#L637), [`cckp_lemma43_mathlib`](https://github.com/derekblair/math-proofs/blob/f0715f80022a1b7f1f23576da502c88ca5fb6db6/research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Claim46_Main.lean#L669)

```lean
theorem cckp_lemma43 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k)
    (hM : IsMatchingSet G M)
    (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k

theorem cckp_lemma43_mathlib {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C M : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hMC : M ⊆ C)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    M.card ≤ 2 * k - 1
```

## T31

**E · modular version** · #226 · namespace `KGen.CCKP43M`

[`research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGen/CCKP43M/Main.lean`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGen/CCKP43M/Main.lean) at `c8cec2d7c635ef5e67f8679d77d8278278858c02`

[`cckp_lemma43_mathlib`](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGen/CCKP43M/Main.lean#L237)

```lean
theorem cckp_lemma43_mathlib {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C M : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hMC : M ⊆ C)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    M.card ≤ 2 * k - 1
```

## T32

**C · separate draft cap 10** · #269 · namespace `K4D10Z`

[`research/dossiers/strong-clique-c8-free-delta10-k4-wip/lean/src/K4D10Z/Thm.lean`](https://github.com/derekblair/math-proofs/blob/6aaa8362938ce9fbd4c2410632aff8c89512b166/research/dossiers/strong-clique-c8-free-delta10-k4-wip/lean/src/K4D10Z/Thm.lean) at `6aaa8362938ce9fbd4c2410632aff8c89512b166`

[`c8free_strongClique_le_d10`](https://github.com/derekblair/math-proofs/blob/6aaa8362938ce9fbd4c2410632aff8c89512b166/research/dossiers/strong-clique-c8-free-delta10-k4-wip/lean/src/K4D10Z/Thm.lean#L21)

```lean
theorem c8free_strongClique_le_d10
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : G.maxDegree ≤ 10)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (10 - 3)
```
