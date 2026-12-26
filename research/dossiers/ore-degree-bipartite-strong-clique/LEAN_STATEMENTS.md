# Draft Lean 4 / Mathlib statements (TEXT ONLY — not compiled; no Lean builds while Δ=9 chains run)

```lean
import Mathlib

open SimpleGraph Finset

namespace OreStrongClique

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges `e f` of `G` are at distance ≤ 2 in `L(G)`: they share a vertex, or some edge of `G`
joins an endpoint of `e` to an endpoint of `f`. -/
def Close (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∃ x ∈ e, ∃ y ∈ f, x = y ∨ G.Adj x y

/-- `S` is a strong clique of `G` (a clique in `L(G)^2`). -/
def IsStrongClique (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, Close G e f

/-- Ore-degree of `H` in `G`: max over edges `xy` of `H` of `deg_G x + deg_G y` (0 if no edges). -/
def oreDeg (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] : ℕ :=
  H.edgeFinset.sup
    (Sym2.lift ⟨fun x y => G.degree x + G.degree y, fun x y => Nat.add_comm _ _⟩)

/-- Main theorem (KMP had 620/1987). -/
theorem bipartite_card_le (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hbip : H.Colorable 2) (hS : IsStrongClique G H.edgeFinset) :
    (H.edgeFinset.card : ℝ) ≤ (2991 / 10000 : ℝ) * (oreDeg G H : ℝ) ^ 2 := by
  sorry

/-- Key new inequality (Step 1): with KMP's notation, `Δ·|E(F)| ≤ Δ(F)·Π + Σ_{x∈B_X} h_x f_x`.
Stated abstractly: weights `f_u ≤ D` and per-edge covering inequality. -/
theorem step1_abstract {ι κ : Type*} (E : Finset (ι × κ)) (a : ι → ℕ) (b : κ → ℕ) (h : ι → ℕ)
    (Δ D : ℕ) (fX : ι → ℕ) (fY : κ → ℕ)
    (hfX : ∀ x, fX x = (E.filter (·.1 = x)).card) (hfY : ∀ y, fY y = (E.filter (·.2 = y)).card)
    (hD : ∀ x, fX x ≤ D) (hD' : ∀ y, fY y ≤ D)
    (hcov : ∀ p ∈ E, Δ ≤ b p.2 + a p.1 + h p.1) :
    Δ * E.card ≤ D * (∑ y in E.image Prod.snd, b y + ∑ x in E.image Prod.fst, a x)
                 + ∑ x in E.image Prod.fst, h x * fX x := by
  sorry

/-- Lemma C (certified by `cert.py` / `cert2.py`). -/
theorem lemmaC (t d ε : ℝ) (ht : 0 < t) (ht1 : t < 1) (hd : 0 < d) (hdt : d ≤ t)
    (hds : d < 1 - t) (hε : 0 ≤ ε)
    (hcap1 : ε ≤ (2991 / 10000) * (1 - t) ^ 2)
    (hcap2 : ε ≤ d * (1 - t - d) + (2991 / 10000) * d ^ 2 * (1 - t - d) ^ 2
                 / (d ^ 2 + (2991 / 10000) * (1 - t - d) ^ 2)) :
    t * (1 - t) + ε - (t / d) * ε ^ 2 / (t ^ 2 + ε) ≤ 2991 / 10000 := by
  sorry

/-- Faron–Postle reduction (FP Thm 1.9 = KMP Thm 1.5) as an axiom-free target statement. -/
theorem fp_reduction (a : ℝ) (ha : 1/4 ≤ a ∧ a ≤ 1/3) (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : IsStrongClique G H.edgeFinset)
    (hyp : ∀ H' : SimpleGraph V, ∀ _ : DecidableRel H'.Adj, H' ≤ H → H'.Colorable 2 →
      H'.edgeFinset.card < H.edgeFinset.card →
      (H'.edgeFinset.card : ℝ) ≤ a * (oreDeg G H' : ℝ) ^ 2) :
    (H.edgeFinset.card : ℝ) ≤ (1 + a) / 4 * (oreDeg G H : ℝ) ^ 2 := by
  sorry
-- NOTE: FP's hypothesis uses σ in G[V(H')]; since σ_{G[V(H')]} ≤ σ_G, the version above with
-- σ_G is implied by (weaker than) FP's; a faithful formalisation should use the induced host.

/-- Corollary: general Ore form and Δ form. -/
theorem strongClique_ore (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hS : IsStrongClique G H.edgeFinset) :
    (H.edgeFinset.card : ℝ) ≤ (12991 / 40000) * (oreDeg G H : ℝ) ^ 2 := by
  sorry

end OreStrongClique
```

Notes: `step1_abstract` is schematic (sums over the appropriate vertex sets B_X, B_Y); the real
formalisation would follow KMP's sets A, C, B, F. Lemma C would be proved in Lean by porting the
box certificate (e.g. via a verified interval-arithmetic tactic) — out of scope for now.
