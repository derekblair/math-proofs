import Mathlib

/-!
# Tame and strongly tame pairs (Mijailovic–Petrache, arXiv:2612.06772, §3–§5)

Layers (§3), the Lemma 5.2 form of tameness (`Tame`), the covering condition of Definition 5.3
(`Covering`) and strong tameness. A finite connected distance-regular graph is given by its intersection
numbers `b c a : ℕ → ℕ` (`IsDRG`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace TQ

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A perfect matching of the bipartite graph with sides `L`, `R` (disjoint copies) and edge relation `e`:
a bijection `L → R` along `e`. -/
def HasPM (L R : Finset V) (e : V → V → Prop) : Prop :=
  ∃ f : V → V, (∀ u ∈ L, f u ∈ R ∧ e u (f u)) ∧ Set.InjOn f ↑L ∧ Set.SurjOn f ↑L ↑R

/-- A vertex cover of that bipartite graph, as a set of tagged vertices (`inl` = left copy, `inr` = right copy). -/
def IsVC (L R : Finset V) (e : V → V → Prop) (C : Finset (V ⊕ V)) : Prop :=
  C ⊆ L.disjSum R ∧ ∀ u ∈ L, ∀ v ∈ R, e u v → Sum.inl u ∈ C ∨ Sum.inr v ∈ C

/-- A minimum vertex cover. -/
def IsMinVC (L R : Finset V) (e : V → V → Prop) (C : Finset (V ⊕ V)) : Prop :=
  IsVC L R e C ∧ ∀ C', IsVC L R e C' → #C ≤ #C'

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `Γ*_x(y)`: neighbours of `y` at distance `d(x,y)` from `x`. -/
def star (x y : V) : Finset V := {u ∈ G.neighborFinset y | G.dist u x = G.dist x y}
/-- `Γ⁺_x(y)`: neighbours of `y` at distance `d(x,y)+1` from `x`. -/
def plus (x y : V) : Finset V := {u ∈ G.neighborFinset y | G.dist u x = G.dist x y + 1}
/-- `Γ⁻¹_x(y)`. -/
def Lm (x y : V) : Finset V :=
  {u ∈ star G x y | ∃ v ∈ star G y x, G.dist u v = G.dist x y - 1}
/-- `Γ⁰_x(y)`. -/
def L0 (x y : V) : Finset V :=
  {u ∈ plus G x y | ∃ v ∈ plus G y x, G.dist u v = G.dist x y}
/-- `Γ¹_x(y)`. -/
def Lp (x y : V) : Finset V :=
  {u ∈ plus G x y \ L0 G x y | ∃ v ∈ plus G y x \ L0 G y x, G.dist u v = G.dist x y + 1}

/-- Tameness at `(x,y)` in the equivalent form of Lemma 5.2: `d_x = d_y` and each `Bⁱ(x,y)`
(left side `Γⁱ_y(x) ⊆ Γ(x)`, right side `Γⁱ_x(y) ⊆ Γ(y)`, edges at distance `d(x,y)+i`) has a perfect matching. -/
def Tame (x y : V) : Prop :=
  G.degree x = G.degree y ∧
  HasPM (Lm G y x) (Lm G x y) (fun u v => G.dist u v = G.dist x y - 1) ∧
  HasPM (L0 G y x) (L0 G x y) (fun u v => G.dist u v = G.dist x y) ∧
  HasPM (Lp G y x) (Lp G x y) (fun u v => G.dist u v = G.dist x y + 1)

/-- The covering condition (Definition 5.3): minimum vertex covers `C⁻¹` of `B⁻¹` and `C¹` of `B¹` such that
every mixed pair (Lemma 3.3(iv)) `(u,w)` with `u ∉ Γ⁰_y(x)` and `w ∉ Γ⁰_x(y)` has an endpoint in `C⁻¹ ∪ C¹`. -/
def Covering (x y : V) : Prop :=
  ∃ Cm Cp : Finset (V ⊕ V),
    IsMinVC (Lm G y x) (Lm G x y) (fun u v => G.dist u v = G.dist x y - 1) Cm ∧
    IsMinVC (Lp G y x) (Lp G x y) (fun u v => G.dist u v = G.dist x y + 1) Cp ∧
    ∀ u ∈ G.neighborFinset x, ∀ w ∈ G.neighborFinset y,
      ((u ∈ star G y x ∧ w ∈ plus G x y) ∨ (u ∈ plus G y x ∧ w ∈ star G x y)) →
      G.dist u w = G.dist x y → u ∉ L0 G y x → w ∉ L0 G x y →
      (Sum.inl u ∈ Cm ∪ Cp ∨ Sum.inr w ∈ Cm ∪ Cp)

/-- Strongly tame at `(x,y)` (Definition 5.3). -/
def StronglyTame (x y : V) : Prop := Tame G x y ∧ Covering G x y

/-- `G` is a (finite, connected) distance-regular graph with intersection numbers `b`, `c`, `a`:
for all `u v` with `j = d(u,v)`, `v` has `b j`, `a j`, `c j` neighbours at distance `j+1`, `j`, `j-1` from `u`. -/
structure IsDRG (b c a : ℕ → ℕ) : Prop where
  conn : G.Connected
  hb : ∀ u v, #{w ∈ G.neighborFinset v | G.dist u w = G.dist u v + 1} = b (G.dist u v)
  ha : ∀ u v, #{w ∈ G.neighborFinset v | G.dist u w = G.dist u v} = a (G.dist u v)
  hc : ∀ u v, #{w ∈ G.neighborFinset v | G.dist u w + 1 = G.dist u v} = c (G.dist u v)

end

end TQ
