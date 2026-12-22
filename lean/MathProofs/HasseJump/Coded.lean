import MathProofs.HasseJump.Cost
import MathProofs.HasseJump.Run

/-!
# The programme on coded inputs

The programme's tables are positional: a state speaks about the positions of a bag, never about
its elements. So relabeling the vertices of a schedule by an injective map changes no table
(`store_map`), and the universes of states matter only at the sizes of the bags (`store_congrU`).
On a schedule of a forest, every value in a table is the size of a selection realized for a
relation of arcs, so at most the number of vertices (`store_values_le`).
-/

namespace HasseJump

open HasseTreedepth Param

/-! ### Relabeling the vertices -/

section Transfer

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {φ : V → W}

/-- The schedule with its vertices relabeled. -/
def mapS (φ : V → W) (S : Schedule V) : Schedule W := S.map fun p => (φ p.1, p.2.map φ)

omit [DecidableEq V] [DecidableEq W] in
theorem getD_map_default {α β : Type*} (g : α → β) (l : List α) (i : ℕ) (d : α) :
    (l.map g).getD i (g d) = g (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

omit [DecidableEq V] [DecidableEq W] in
theorem getD_mapS (S : Schedule V) (i : ℕ) (v0 : V) :
    (mapS φ S).getD i (φ v0, []) = (φ (S.getD i (v0, [])).1, (S.getD i (v0, [])).2.map φ) :=
  getD_map_default (fun p : V × List V => (φ p.1, p.2.map φ)) S i (v0, [])

theorem eqV_map (hφ : Function.Injective φ) (v0 : V) (l l' : List V) :
    eqV (φ v0) (l.map φ) (l'.map φ) = eqV v0 l l' := by
  simp only [eqV, List.length_map, getD_map_default, hφ.eq_iff]

theorem isChild_map (hφ : Function.Injective φ) (v0 : V) (S : Schedule V) (j i : ℕ) :
    isChild (φ v0) (mapS φ S) j i = isChild v0 S j i := by
  unfold isChild
  rw [getD_mapS, getD_mapS]
  simp only [List.length_map]
  rw [show (S.getD i (v0, [])).2.map φ ++ [φ (S.getD i (v0, [])).1] =
    ((S.getD i (v0, [])).2 ++ [(S.getD i (v0, [])).1]).map φ by simp, eqV_map hφ]

omit [DecidableEq V] [DecidableEq W] in
theorem arcsFold_map {cov : V → V → Bool} {cov' : W → W → Bool}
    (hcov : ∀ x y, cov' (φ x) (φ y) = cov x y) (U : List State) (B : List V) (v : V)
    (T : Table) : arcsFold U cov' (B.map φ) (φ v) T = arcsFold U cov B v T := by
  rw [arcsFold_eq_foldl, arcsFold_eq_foldl, List.length_map]
  congr 1
  funext T k
  simp only [arcsStep, List.length_map, getD_map_default, hcov]

omit [DecidableEq V] [DecidableEq W] in
theorem nodeTab_map {cov : V → V → Bool} {cov' : W → W → Bool}
    (hcov : ∀ x y, cov' (φ x) (φ y) = cov x y) (U : ℕ → List State) (a : List V) (v : V)
    (cs : List Table) : nodeTab U cov' (a.map φ) (φ v) cs = nodeTab U cov a v cs := by
  rw [nodeTab_eq, nodeTab_eq, List.length_map,
    show a.map φ ++ [φ v] = (a ++ [v]).map φ by simp, arcsFold_map hcov]

/-- **Relabeling the vertices changes no table.** -/
theorem store_map (hφ : Function.Injective φ) {cov : V → V → Bool} {cov' : W → W → Bool}
    (hcov : ∀ x y, cov' (φ x) (φ y) = cov x y) (U : ℕ → List State) (v0 : V) (S : Schedule V) :
    store U cov' (φ v0) (mapS φ S) = store U cov v0 S := by
  unfold store
  rw [show (mapS φ S).length = S.length from List.length_map _]
  congr 1
  funext st i
  simp only [getD_mapS, isChild_map hφ, nodeTab_map hcov]

omit [DecidableEq W] in
/-- The universes of states matter only at the sizes of the bags. -/
theorem store_congrU {U U' : ℕ → List State} (cov : V → V → Bool) (v0 : V) (S : Schedule V)
    (hU : ∀ p ∈ S, U (p.2.length + 1) = U' (p.2.length + 1)) :
    store U cov v0 S = store U' cov v0 S := by
  unfold store
  refine List.foldl_ext _ _ _ fun st i hi => ?_
  have hi' : i < S.length := List.mem_range.1 hi
  have hp : S.getD i (v0, []) ∈ S := by
    rw [getD_of_lt _ hi']; exact List.getElem_mem hi'
  simp only [nodeTab_eq, hU _ hp]

end Transfer

/-! ### The values on a schedule of a forest -/

section Values

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
theorem cardRel_le_card {S : V → V → Bool} (h : OutOk S) : cardRel S ≤ Fintype.card V := by
  unfold cardRel
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    fun p hp p' hp' he => ?_
  simp only [arcsOf, Finset.coe_filter, Set.mem_ofPred_eq] at hp hp'
  exact Prod.ext he (h _ _ _ hp.2 (he ▸ hp'.2))

/-- **Every value is at most the number of vertices**, on a schedule of a forest. -/
theorem store_values_le {parent : V → Option V} {S : Schedule V} (U : ℕ → List State)
    (hU : ∀ b s, s ∈ U b ↔ s ∈ allStates b) (cov : V → V → Bool)
    (hasym : ∀ x y, cov x y = true → cov y x = false) (hS : IsSched parent S) (v0 : V) :
    ∀ T ∈ store U cov v0 S, ∀ e ∈ T, e.2 ≤ Fintype.card V := by
  intro T hT e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hi' : i < S.length := by rwa [store_length] at hi
  have hc := store_correct (v0 := v0) U hU cov hasym hS i hi'
  rw [getD_of_lt _ hi] at hc
  obtain ⟨Ssel, lam, hr, hle, -⟩ := hc.real e he
  exact hle.trans (cardRel_le_card hr.2.1)

end Values

end HasseJump
