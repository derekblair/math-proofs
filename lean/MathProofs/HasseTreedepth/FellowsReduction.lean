import MathProofs.HasseTreedepth.CliqueGadget
import MathProofs.HasseTreedepth.ListEquitable

/-!
# The reduction of Fellows et al., assembled

For a graph `G` on `W` with classes `col : W → Fin k`, `eqGraph G col` is the Equitable Coloring
instance of Fellows et al. (*Inform. Comput.* 209 (2011), §2.2, Theorems 3 and 4): the gadget
forest of `CliqueGadget.lean` with its number list targets, padded and joined to a clique on the
`r = 2 k^3 + 4 k^2` colors as in `ListEquitable.lean`.

* `multiClique_iff_equitable`: for `k ≠ 1`, `G` has a multicolored clique iff `eqGraph G col`
  has an equitable `r`-coloring.
* `equitable_iff_equitableAtMost`: on `eqGraph G col` this is the question of Fellows et al.,
  a proper coloring with at most `r` colors whose used classes differ by at most one, because the
  clique on the colors forces all `r` colors.
* `treedepthLE_eqGraph`: `eqGraph G col` has treedepth at most `r + 3`.
* `card_eVert_le`: it has at most `35 (n + k + 1)^11` vertices, where `n = |W|`.
-/

universe u

namespace HasseTreedepth

namespace Fellows

open Finset

/-- The number of colors of the Equitable Coloring instance. -/
def numColors (k : ℕ) : ℕ := 2 * k ^ 3 + 4 * k ^ 2

theorem card_color (k : ℕ) : Fintype.card (Color k) = numColors k := Color.card k

variable {W : Type u} [Fintype W] [LinearOrder W] (G : SimpleGraph W) [DecidableRel G.Adj]
  {k : ℕ} (col : W → Fin k)

/-- The vertices of the Equitable Coloring instance: the gadget forest, its padding, and the
colors. -/
abbrev EVert := (NVert G col ⊕ PadVert (NVert G col) (target G col)) ⊕ Color k

/-- Named instances keep instance terms over `EVert` small enough for instance search when
`EVert` is nested in larger types. -/
instance instDecidableEqEVert : DecidableEq (EVert G col) :=
  inferInstanceAs (DecidableEq ((NVert G col ⊕ PadVert (NVert G col) (target G col)) ⊕ Color k))

instance instFintypeEVert : Fintype (EVert G col) :=
  inferInstanceAs (Fintype ((NVert G col ⊕ PadVert (NVert G col) (target G col)) ⊕ Color k))

/-- **The Equitable Coloring instance of Fellows et al.** -/
def eqGraph : SimpleGraph (EVert G col) :=
  listJoin (padGraph (forest G col) (target G col)) (padLists (lists G col) (target G col))

/-- **Fellows et al., Theorems 3 and 4 (correctness).** For `k ≠ 1`, `G` has a multicolored
clique iff `eqGraph G col` has an equitable coloring with `2 k^3 + 4 k^2` colors. -/
theorem multiClique_iff_equitable (hk : k ≠ 1) :
    MultiClique G col ↔ ∃ c : EVert G col → Fin (numColors k), Equitable (eqGraph G col) c := by
  rw [multiClique_iff_numberList G col hk, numberList_iff_listEquitable,
    listEquitable_iff_equitable, ← card_color]
  rfl

/-- The colors form a clique on `numColors k` vertices. -/
noncomputable def colorVertex (i : Fin (numColors k)) : EVert G col :=
  .inr ((Fintype.equivFin (Color k)).symm (Fin.cast (card_color k).symm i))

theorem colorVertex_adj (i j : Fin (numColors k)) (hij : i ≠ j) :
    (eqGraph G col).Adj (colorVertex G col i) (colorVertex G col j) := by
  intro h
  apply hij
  have := (Fintype.equivFin (Color k)).symm.injective h
  exact Fin.cast_injective _ this

/-- **At most `r` colors.** On `eqGraph G col`, the question of Fellows et al. has the same
answer as the existence of an equitable coloring with all `numColors k` classes counted. -/
theorem equitable_iff_equitableAtMost :
    (∃ c : EVert G col → Fin (numColors k), Equitable (eqGraph G col) c) ↔
      EquitableAtMost (eqGraph G col) (numColors k) :=
  exists_equitable_iff_equitableAtMost _ (colorVertex_adj G col)

/-- **Treedepth.** `eqGraph G col` has treedepth at most `numColors k + 3`: the colors on a path
above the gadget forest of depth three. -/
theorem treedepthLE_eqGraph : TreedepthLE (eqGraph G col).Adj (numColors k + 3) := by
  have h := treedepthLE_listJoin_pad (C := Color k)
    (Selection.treedepthLE_graph (own G col) (z := Z1 W)) (lists G col) (target G col)
  rw [card_color] at h
  exact h

/-! ### Size -/

omit [LinearOrder W] in
theorem card_dart_le : Fintype.card (Dart G col) ≤ Fintype.card W * Fintype.card W := by
  have := Fintype.card_subtype_le (α := W × W) fun d => G.Adj d.1 d.2 ∧ col d.1 ≠ col d.2
  rwa [Fintype.card_prod] at this

theorem card_grand : Fintype.card (Grand G col) = Fintype.card (Dart G col) * ((k - 1) * Z0 W) := by
  rw [← sum_card_fiber (own G col), sum_congr rfl fun d _ => card_own G col d, sum_const,
    card_univ, smul_eq_mul]

theorem card_nVert : Fintype.card (NVert G col) = Fintype.card (Dart G col) +
    Fintype.card (Dart G col) * (Z1 W + 1) + Fintype.card (Dart G col) * ((k - 1) * Z0 W) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_grand,
    Nat.add_assoc]

theorem card_padVert_le {V : Type*} [Fintype V] {C : Type*} [Fintype C] (h : C → ℕ) :
    Fintype.card (PadVert V h) ≤ Fintype.card C * Fintype.card V + 1 := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  have h1 : ∑ c, Fintype.card (Fin (Fintype.card V - h c)) ≤ ∑ _c : C, Fintype.card V :=
    sum_le_sum fun c _ => by rw [Fintype.card_fin]; exact Nat.sub_le _ _
  rw [sum_const, card_univ, smul_eq_mul] at h1
  have h2 : extraCount V h ≤ 1 := by unfold extraCount; split_ifs <;> omega
  omega

/-- **Size.** `eqGraph G col` has at most `35 (n + k + 1)^11` vertices. -/
theorem card_eVert_le :
    Fintype.card (EVert G col) ≤ 35 * (Fintype.card W + k + 1) ^ 11 := by
  set N := Fintype.card W + k + 1 with hN
  have hN1 : 0 < N := by omega
  have hn : Fintype.card W ≤ N := by omega
  have hk : k ≤ N := by omega
  have hpow : ∀ {a b : ℕ}, a ≤ b → N ^ a ≤ N ^ b := fun h => Nat.pow_le_pow_right hN1 h
  have hD : Fintype.card (Dart G col) ≤ N ^ 2 :=
    (card_dart_le G col).trans (by rw [pow_two]; exact Nat.mul_le_mul hn hn)
  have hZ1 : Z1 W ≤ N ^ 6 := Nat.pow_le_pow_left hn 6
  have hZ0 : Z0 W ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hn hn
  have hV : Fintype.card (NVert G col) + 1 ≤ 5 * N ^ 8 := by
    rw [card_nVert]
    have e1 : Fintype.card (Dart G col) * (Z1 W + 1) ≤ N ^ 2 * (N ^ 6 + 1) :=
      Nat.mul_le_mul hD (by omega)
    have e2 : Fintype.card (Dart G col) * ((k - 1) * Z0 W) ≤ N ^ 2 * (N * N ^ 2) :=
      Nat.mul_le_mul hD (Nat.mul_le_mul (by omega) hZ0)
    have e3 : N ^ 2 * (N ^ 6 + 1) = N ^ 8 + N ^ 2 := by ring
    have e4 : N ^ 2 * (N * N ^ 2) = N ^ 5 := by ring
    have e5 : N ^ 2 ≤ N ^ 8 := hpow (by norm_num)
    have e6 : N ^ 5 ≤ N ^ 8 := hpow (by norm_num)
    have e7 : 1 ≤ N ^ 8 := Nat.one_le_pow _ _ hN1
    omega
  have hC : numColors k + 1 ≤ 7 * N ^ 3 := by
    unfold numColors
    have e1 : k ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hk 3
    have e2 : k ^ 2 ≤ N ^ 3 := (Nat.pow_le_pow_left hk 2).trans (hpow (by norm_num))
    have e3 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN1
    omega
  have hP := card_padVert_le (V := NVert G col) (target G col)
  rw [card_color] at hP
  rw [Fintype.card_sum, Fintype.card_sum, card_color]
  calc Fintype.card (NVert G col) + Fintype.card (PadVert (NVert G col) (target G col)) +
        numColors k
      ≤ (Fintype.card (NVert G col) + 1) * (numColors k + 1) := by
        have : (Fintype.card (NVert G col) + 1) * (numColors k + 1) =
            Fintype.card (NVert G col) + numColors k * Fintype.card (NVert G col) + 1 +
              numColors k := by ring
        omega
    _ ≤ (5 * N ^ 8) * (7 * N ^ 3) := Nat.mul_le_mul hV hC
    _ = 35 * N ^ 11 := by ring

end Fellows

end HasseTreedepth
