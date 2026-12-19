import MathProofs.HasseTreedepth.Reduction
import MathProofs.HasseTreedepth.GadgetForest
import MathProofs.HasseTreedepth.Height
import MathProofs.HasseTreedepth.Padding

/-!
# Hasse-treedepth hardness of counting linear extensions: the reduction

Let `G` be a graph on `n` vertices and `r > 0` a number of colors. Pad `G` with a clique on
`q = padCount n r < r` new vertices, so that every class of a balanced coloring has
`s = padClass n r` vertices, and for each prime `p` let `RedPoset G r p`, ordered by
`redLt G r p`, be the gadget poset of the padded graph. Then (`hasseTreedepth_reduction`):

* `G` has an equitable `r`-coloring iff, for some prime `p` with
  `redBase G r < p ≤ cutoff (redBase G r)`, the number of linear extensions of `RedPoset G r p` is
  not divisible by `p`;
* `redBase G r ≤ (n + r + 1)^4`, so the window holds polynomially many candidates;
* every `RedPoset G r p` is a strict order with height at most `3 r + 9` and at most
  `(n + r + 2)^4 (p + 1)` elements, and if `G` has treedepth at most `d`, its Hasse diagram has
  treedepth at most `r * max d (r - 1) + 2 r + 6`.

So an algorithm counting linear extensions in time `f(t) * poly(size)`, where `t` is the treedepth
of the Hasse diagram (or `t` plus the height), decides whether a graph of treedepth `d` has an
equitable `r`-coloring in time `f'(d + r) * poly(n)`, if the posets are built in polynomial time. That this makes Equitable Coloring
fixed-parameter tractable in treedepth plus the number of colors, a W[1]-hard parameterization, is
complexity theory outside this development.
-/

universe u

namespace HasseTreedepth

open Finset

variable {V : Type u} [Fintype V] (G : SimpleGraph V) (r : ℕ)

/-- The poset of the reduction for the prime `p`: the gadget of `G` padded for `r` colors. -/
abbrev RedPoset (p : ℕ) : Type u :=
  Elem (V ⊕ Fin (padCount (Fintype.card V) r)) (PadEdge G (padCount (Fintype.card V) r)) r p
    (padClass (Fintype.card V) r)

/-- The strict order of `RedPoset G r p`. -/
abbrev redLt (p : ℕ) : RedPoset G r p → RedPoset G r p → Prop :=
  prec (padLeft G _) (padRight G _)

/-- The primes of the reduction lie in `(redBase G r, cutoff (redBase G r)]`. -/
def redBase [DecidableRel G.Adj] : ℕ :=
  windowBase (V ⊕ Fin (padCount (Fintype.card V) r)) (PadEdge G (padCount (Fintype.card V) r)) r
    (padClass (Fintype.card V) r)

/-- **Correctness**, for any base `D ≥ redBase G r` of the window. -/
theorem exists_equitable_iff_exists_prime_of_le [DecidableEq V] [DecidableRel G.Adj] (hr : 0 < r)
    {D : ℕ} (hD : redBase G r ≤ D) :
    (∃ c : V → Fin r, Equitable G c) ↔
      ∃ p : ℕ, p.Prime ∧ D < p ∧ p ≤ cutoff D ∧
        ¬ p ∣ extCount (redLt G r p) (univ : Finset (RedPoset G r p)) := by
  rw [exists_equitable_iff G hr]
  exact exists_coloring_iff_exists_prime_of_le _ _ r _ (card_padVertices hr) hD

/-- **Correctness.** `G` has an equitable `r`-coloring iff some prime of the window does not
divide the number of linear extensions of its poset. -/
theorem exists_equitable_iff_exists_prime [DecidableEq V] [DecidableRel G.Adj] (hr : 0 < r) :
    (∃ c : V → Fin r, Equitable G c) ↔
      ∃ p : ℕ, p.Prime ∧ redBase G r < p ∧ p ≤ cutoff (redBase G r) ∧
        ¬ p ∣ extCount (redLt G r p) (univ : Finset (RedPoset G r p)) :=
  exists_equitable_iff_exists_prime_of_le G r hr le_rfl

/-- **Parameter.** Hasse treedepth is bounded by the treedepth of `G` and `r`. -/
theorem treedepthLE_redLt (hr : 0 < r) {d : ℕ} (hd : TreedepthLE G.Adj d) (p : ℕ) :
    TreedepthLE (HasseAdj (redLt G r p)) (r * max d (r - 1) + 2 * r + 6) := by
  have hq := padCount_lt (Fintype.card V) hr
  have hm : r * max d (padCount (Fintype.card V) r) ≤ r * max d (r - 1) :=
    Nat.mul_le_mul_left r (max_le_max le_rfl (by omega))
  exact (treedepthLE_hasse (r := r) (p := p) (s := padClass (Fintype.card V) r)
    (treedepthLE_pad hd _)).mono (fun _ _ h => Or.inl h) (by omega)

/-- **Height.** -/
theorem heightLE_redLt (p : ℕ) : HeightLE (redLt G r p) (3 * r + 9) := heightLE_gadget

/-- **Window size.** -/
theorem redBase_le [DecidableRel G.Adj] :
    redBase G r ≤ (Fintype.card V + r + 1) ^ 4 := by
  have h1 := card_padVertices_le (V := V) (r := r)
  have h2 := card_padEdge_le_sq (r := r) G
  have h3 := padClass_le_card_add (V := V) (r := r)
  have h4 : r ≤ Fintype.card V + r := Nat.le_add_left _ _
  unfold redBase windowBase
  rw [Petal.card_eq]
  calc _ ≤ (Fintype.card V + r) * (Fintype.card V + r) +
        (Fintype.card V + r) * (Fintype.card V + r) +
        (Fintype.card V + r) * (Fintype.card V + r) *
          ((Fintype.card V + r) * (Fintype.card V + r)) +
        (Fintype.card V + r) + (Fintype.card V + r) * (Fintype.card V + r) +
        (Fintype.card V + r) := by gcongr
    _ ≤ (Fintype.card V + r + 1) ^ 4 := by ring_nf; omega

/-- **Instance size.** -/
theorem card_redPoset_le [DecidableRel G.Adj] (p : ℕ) :
    Fintype.card (RedPoset G r p) ≤ (Fintype.card V + r + 2) ^ 4 * (p + 1) := by
  have h1 := card_padVertices_le (V := V) (r := r)
  have h2 := card_padEdge_le_sq (r := r) G
  have h4 : r ≤ Fintype.card V + r := Nat.le_add_left _ _
  rw [Elem.card_eq]
  calc _ ≤ (Fintype.card V + r + 4) + (Fintype.card V + r + 2) * p +
        (Fintype.card V + r) * p + (Fintype.card V + r) + (Fintype.card V + r) * p +
        (Fintype.card V + r) + (Fintype.card V + r) * (Fintype.card V + r) * p +
        (Fintype.card V + r) * (Fintype.card V + r) +
        (Fintype.card V + r) * (Fintype.card V + r) +
        (Fintype.card V + r) * (Fintype.card V + r) +
        (Fintype.card V + r) * (Fintype.card V + r) *
          ((Fintype.card V + r) * (Fintype.card V + r)) := by gcongr <;> omega
    _ ≤ (Fintype.card V + r + 2) ^ 4 * (p + 1) := by ring_nf; omega

/-- **Headline: the reduction.** For a graph `G` of treedepth at most `d` and `r > 0` colors:
`G` has an equitable `r`-coloring iff some prime `p` of a window of polynomial size does not
divide the number of linear extensions of `RedPoset G r p`; and every `RedPoset G r p` is a
strict order of polynomial size whose Hasse diagram has treedepth at most
`r * max d (r - 1) + 2 r + 6` and whose height is at most `3 r + 9`. -/
theorem hasseTreedepth_reduction [DecidableEq V] [DecidableRel G.Adj] (hr : 0 < r) {d : ℕ}
    (hd : TreedepthLE G.Adj d) :
    ((∃ c : V → Fin r, Equitable G c) ↔
        ∃ p : ℕ, p.Prime ∧ redBase G r < p ∧ p ≤ cutoff (redBase G r) ∧
          ¬ p ∣ extCount (redLt G r p) (univ : Finset (RedPoset G r p))) ∧
      redBase G r ≤ (Fintype.card V + r + 1) ^ 4 ∧
      ∀ p : ℕ, IsStrictOrder (RedPoset G r p) (redLt G r p) ∧
        TreedepthLE (HasseAdj (redLt G r p)) (r * max d (r - 1) + 2 * r + 6) ∧
        HeightLE (redLt G r p) (3 * r + 9) ∧
        Fintype.card (RedPoset G r p) ≤ (Fintype.card V + r + 2) ^ 4 * (p + 1) :=
  ⟨exists_equitable_iff_exists_prime G r hr, redBase_le G r, fun p =>
    ⟨inferInstance, treedepthLE_redLt G r hr hd p, heightLE_redLt G r p,
      card_redPoset_le G r p⟩⟩

end HasseTreedepth
