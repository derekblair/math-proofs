# Lean formalization plan: β ≤ 2991/10000 for bipartite Ore-degree strong cliques
TEXT ONLY — nothing here has been compiled. No Lean builds until the Δ=9 chains finish.
Constraints: Lean 4 + Mathlib; Lemma C via a kernel-checked box cover (`decide +kernel` on concrete ℚ data);
NO `native_decide`; final `#print axioms` must show only propext, Classical.choice, Quot.sound.

## 0. Architecture (files)
```
OreClique/Defs.lean          -- Close, IsStrongClique, oreDeg (σ), restriction to induced host
OreClique/Counting.lean      -- KMP decomposition A,C,B,F and (2.1)-(2.3); Step 1 double count (new)
OreClique/AMGM.lean          -- per-vertex inequality hf/Δ ≤ p²h+q²f and its summed form
OreClique/OneStep.lean       -- KMP one-step bound Γ(Δ,σ) given an IH constant β (used for F)
OreClique/RealIneq.lean      -- ψ tangent identity, monotonicity lemmas, box soundness theorem
OreClique/Cert/Tree.lean     -- certificate tree type + Bool checker on ℚ
OreClique/Cert/Data.lean     -- generated data: the 39,977-box tree (≈ 2–4 MB of ℚ literals)
OreClique/Cert/LemmaC.lean   -- lemmaC := sound (by decide +kernel)
OreClique/Main.lean          -- strong induction ⇒ |E(H)| ≤ 2991/10000 σ²
OreClique/FP.lean            -- (phase 3) Faron–Postle Thm 1.9 ⇒ general Ore form 12991/40000 σ², ω ≤ 1.2991Δ²
```

## 1. Combinatorial reduction (Main.lean) — statement
```lean
theorem bipartite_card_le (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hbip : H.Colorable 2) (hS : IsStrongClique G H.edgeFinset) :
    (H.edgeFinset.card : ℝ) ≤ (2991/10000) * (oreDeg G H : ℝ)^2
```
Proof skeleton (strong induction on `H.edgeFinset.card`, generalising over `V`, `G`, `H`):
- Use `Subtype`-based induced host `G.induce (H.support)`; lemma `oreDeg_induce_le`.
  Simpler alternative avoiding type changes: keep the ambient `V` and define degrees *relative to a Finset*
  `degIn G S x := (G.neighborFinset x ∩ S).card`, `oreDegIn G S H`. Then all sub-instances live in the same
  type `V` (F lives on S := B). RECOMMENDED: generalise the whole theorem to `(S : Finset V)`, `H` supported in S,
  σ computed with `degIn G S`. This avoids `induce`/`Subtype` transport entirely.
- Choose v with `H.degree v = Δ` (`Finset.exists_max_image`), 2-colouring `c : V → Fin 2`, WLOG `c v = 0`.
- Sets: `A := H.neighborFinset v`, `C := (G.neighborFinset v ∩ S) \ A`, `B := S \ (insert v (G.neighborFinset v))`,
  `F := H restricted to B` (as `SimpleGraph.fromEdgeSet {e ∈ H.edgeSet | ∀ x ∈ e, x ∈ B}`).
- (2.1) card split; (2.2) `|E_H(C)| ≤ Δ|C|`; (2.3) `Σ_{a∈A} degIn a ≤ Δ(σ − deg v)` and `|E_H(A)| ≤ Σ deg − Π`.
- Step 1 (new): `Δ * |E(F)| ≤ Δ(F) * Π + Σ_{x∈B_X} h x * f x` by `Finset.sum_comm` over `F.edgeFinset`
  oriented X→Y (use the colouring to orient: `F.edgeFinset ≃ {(x,y) | F.Adj x y ∧ c x = 0}`).
- AMGM: `Σ h f ≤ Δ * (Δ²E/(Δ²+E))` (from `(p h − q f)² ≥ 0` per vertex, `h+f ≤ Δ`).
- Step 3: σ-drop lemma `oreDegIn G B F ≤ σ − Δ`; one-step bound `E ≤ Γ(Δ(F), σ−Δ)` (OneStep.lean, which itself
  uses the IH on F[B'] — so the IH must be available for all graphs with fewer edges: strong induction on
  `n := card`, statement `∀ S H, card ≤ n → …`).
- Normalise: t := Δ/σ, d := Δ(F)/σ, ε := E/σ² (σ > 0); apply `lemmaC`; multiply back.
Estimated size: Defs 150, Counting 500–800, AMGM 80, OneStep 300, Main 300 lines.

## 2. Lemma C as a kernel-checkable box cover
### 2a. Real statement (RealIneq.lean)
```lean
def Φ (t d ε : ℝ) := t*(1-t) + ε - (t/d) * ε^2/(t^2+ε)
def U (β t d : ℝ) := min (β*(1-t)^2) (d*(1-t-d) + β*d^2*(1-t-d)^2/(d^2+β*(1-t-d)^2))
theorem lemmaC : ∀ t d ε : ℝ, 0 < t → t < 1 → 0 < d → d ≤ t → d < 1 - t → 0 ≤ ε →
    ε ≤ U (2991/10000) t d → Φ t d ε ≤ 2991/10000
```
### 2b. Leaf bound (all ℚ, no sqrt)
For a box [t0,t1]×[d0,d1] with stored tangent point e0 : ℚ, define (exactly as cert.py)
`Tbar`, `k := max 1 (t0/d1')`, `c := t1^2`, `Ub := min (β(1−t0)²) (d1'(s1−d0) + d1'²X1/(d1'²+X1))`,
`e0' := min e0 Ub`, `ψ e := e − k e²/(c+e)`, `ψ' e := 1 − k(e²+2ce)/(c+e)²`,
`bound := Tbar + ψ e0' + max (ψ' e0' * (0 − e0')) (ψ' e0' * (Ub − e0'))`.
Key real lemma (pure algebra, no analysis): tangent gap identity
`ψ e0 + ψ' e0 * (e − e0) − ψ e = k c² (e − e0)² / ((c+e0)² (c+e))` (field_simp; ring), hence ≥ 0.
Monotonicity lemmas (each a one-line `div_le_div` / `nlinarith`): ψ antitone in k, monotone in c;
d²X/(d²+X) monotone in d and X; t(1−t) ≤ Tbar.
### 2c. Certificate tree and checker (Cert/Tree.lean)
```lean
inductive Cert | leaf (e0 : ℚ) | empty | splitT (l r : Cert) | splitD (l r : Cert)
def check : Cert → (t0 t1 d0 d1 : ℚ) → Bool
  | .empty,      t0, t1, d0, d1 => decide (d0 > t1 ∨ d0 ≥ 1 - t0)
  | .leaf e0,    t0, t1, d0, d1 => decide (leafBound t0 t1 d0 d1 e0 ≤ 2991/10000)
  | .splitT l r, t0, t1, d0, d1 => let m := (t0+t1)/2; check l t0 m d0 d1 && check r m t1 d0 d1
  | .splitD l r, t0, t1, d0, d1 => let m := (d0+d1)/2; check l t0 t1 d0 m && check r t0 t1 m d1
theorem check_sound (c : Cert) (h : check c t0 t1 d0 d1 = true) :
  ∀ t d ε, (t0:ℝ) ≤ t → t ≤ t1 → (d0:ℝ) ≤ d → d ≤ d1 → <domain> → Φ t d ε ≤ 2991/10000
```
Coverage is by construction (the tree is a partition by bisection), so no separate cover check is needed.
`lemmaC` = `check_sound certData (by decide +kernel)` applied on the root box [0,1]×[0,1/2].
### 2d. Kernel cost and mitigations
- Kernel arithmetic on `Nat` literals is GMP-accelerated (add/mul/div/mod/gcd/beq/ble); ℚ ops normalise via
  `Nat.gcd`. Risk: 39,977 leaves × ~60 ℚ ops with denominators up to ~2^60·10^9 — expected seconds-to-minutes
  but unmeasured. Mitigations, in order:
  1. Regenerate a *smaller* tree: use the 3/10 certificate first (≈1,437 boxes) as the pilot.
  2. Replace `limit_denominator(10^9)` tangent points by dyadic rationals with ≤ 2^-30 precision (cheaper gcds).
  3. Use scaled-integer arithmetic (all box endpoints are dyadic: t = i/2^n) and clear denominators so the
     leaf test is a single polynomial inequality in ℤ (`Int.ble`), avoiding gcd entirely.
  4. Split the data into ~20 chunks, one theorem each (keeps elaboration memory bounded).
- `decide +kernel` (not `native_decide`) — `#print axioms lemmaC` must not show `Lean.ofReduceBool`.
- Generator: a Python script `gen_lean_cert.py` emitting `Cert/Data.lean` from cert.py's recursion (same tree).

## 3. Phases and estimates
1. Pilot: Lemma C at β = 3/10 (tree ≈ 1.4k leaves), plus RealIneq + Tree + soundness.   ~1–2 days agent time.
2. Lemma C at 2991/10000 (≈ 40k leaves); measure kernel time; mitigations if needed.     ~0.5–1 day.
3. Combinatorial reduction (Defs, Counting, AMGM, OneStep, Main).                         ~3–5 days.
4. FP Theorem 1.9 for the general/Δ corollaries (separate, 3-page proof).                 ~3–5 days.
Risks: Step 1 double count with orientation; generalising over S to avoid Subtype transport; kernel time.
