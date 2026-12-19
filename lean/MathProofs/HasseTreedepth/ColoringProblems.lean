import MathProofs.HasseTreedepth.Padding

/-!
# The source problems of the hardness chain

Fellows, Fomin, Lokshtanov, Rosamond, Saurabh, Szeider and Thomassen (*Inform. Comput.* 209
(2011), §2.2) show that Equitable Coloring is W[1]-hard parameterized by treewidth plus the number
of colors through the chain

  Multicolored Clique → Number List Coloring → List Equitable Coloring → Equitable Coloring.

This file states the problems of that chain.

* `MultiClique G col`: `G` has a clique with exactly one vertex of each of the `k` colors of
  `col : V → Fin k`.
* `NumberListColorable H L h`: a proper coloring of `H` from the lists `L` that uses every color
  `c` exactly `h c` times.
* `ListEquitable H L`: a proper coloring of `H` from the lists `L` whose color classes, over all
  colors, differ in size by at most one.
* `EquitableAtMost H r`: the question of Fellows et al., a proper coloring with at most `r` colors
  whose color classes differ in size by at most one. Only colors that are used have classes.

`Equitable H c` (`Padding.lean`) counts all `r` classes of `c : V → Fin r`, empty ones included.
It implies `EquitableAtMost`, and the two agree on graphs with a clique on `r` vertices
(`exists_equitable_iff_equitableAtMost`), because such a clique forces every proper coloring by
`Fin r` to use all `r` colors.
-/

universe u v

namespace HasseTreedepth

open Finset

/-- **Multicolored Clique.** `G` has a clique with exactly one vertex of each color of `col`. -/
def MultiClique {V : Type u} {k : ℕ} (G : SimpleGraph V) (col : V → Fin k) : Prop :=
  ∃ x : Fin k → V, (∀ i, col (x i) = i) ∧ ∀ i j, i ≠ j → G.Adj (x i) (x j)

/-- **Number List Coloring.** A proper coloring `f` of `H` with `f v ∈ L v` for every vertex in
which every color `c` has exactly `h c` vertices. -/
def NumberListColorable {V : Type u} {C : Type v} [Fintype V] [DecidableEq C] (H : SimpleGraph V)
    (L : V → Finset C) (h : C → ℕ) : Prop :=
  ∃ f : V → C, (∀ v, f v ∈ L v) ∧ (∀ v w, H.Adj v w → f v ≠ f w) ∧
    ∀ c, (univ.filter fun v => f v = c).card = h c

/-- **List Equitable Coloring.** A proper coloring `f` of `H` with `f v ∈ L v` for every vertex
in which any two color classes, over all colors of `C`, differ in size by at most one. -/
def ListEquitable {V : Type u} {C : Type v} [Fintype V] [DecidableEq C] (H : SimpleGraph V)
    (L : V → Finset C) : Prop :=
  ∃ f : V → C, (∀ v, f v ∈ L v) ∧ (∀ v w, H.Adj v w → f v ≠ f w) ∧
    ∀ c c', (univ.filter fun v => f v = c).card ≤ (univ.filter fun v => f v = c').card + 1

/-- **Equitable Coloring** as posed by Fellows et al.: a proper coloring with at most `r` colors
in which any two color classes differ in size by at most one. The colors are named by `Fin r`,
and only the colors that are used have classes. -/
def EquitableAtMost {V : Type u} [Fintype V] (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ c : V → Fin r, (∀ v w, H.Adj v w → c v ≠ c w) ∧
    ∀ i j, (∃ v, c v = i) → (∃ v, c v = j) →
      (univ.filter fun v => c v = i).card ≤ (univ.filter fun v => c v = j).card + 1

section AtMost

variable {V : Type u} [Fintype V] (H : SimpleGraph V) {r : ℕ}

/-- An equitable `r`-coloring answers the question of Fellows et al. -/
theorem equitableAtMost_of_equitable {c : V → Fin r} (hc : Equitable H c) :
    EquitableAtMost H r :=
  ⟨c, hc.1, fun i j _ _ => hc.2 i j⟩

omit [Fintype V] in
/-- A clique on `r` vertices forces every proper coloring by `Fin r` to use every color. -/
theorem surjective_of_clique {x : Fin r → V} (hx : ∀ i j, i ≠ j → H.Adj (x i) (x j))
    {c : V → Fin r} (hc : ∀ v w, H.Adj v w → c v ≠ c w) : Function.Surjective c := by
  have hinj : Function.Injective (c ∘ x) := by
    intro i j hij
    by_contra hne
    exact hc _ _ (hx i j hne) hij
  intro j
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hinj) j
  exact ⟨x i, hi⟩

/-- **At most `r` colors versus exactly `r` classes.** On a graph with a clique on `r` vertices,
the question of Fellows et al. has the same answer as the existence of an equitable
`r`-coloring with all `r` classes counted. -/
theorem exists_equitable_iff_equitableAtMost {x : Fin r → V}
    (hx : ∀ i j, i ≠ j → H.Adj (x i) (x j)) :
    (∃ c : V → Fin r, Equitable H c) ↔ EquitableAtMost H r := by
  refine ⟨fun ⟨c, hc⟩ => equitableAtMost_of_equitable H hc, ?_⟩
  rintro ⟨c, hcp, hc⟩
  have hs := surjective_of_clique H hx hcp
  exact ⟨c, hcp, fun i j => hc i j (hs i) (hs j)⟩

end AtMost

end HasseTreedepth
