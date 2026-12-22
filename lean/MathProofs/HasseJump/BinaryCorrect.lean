import MathProofs.HasseJump.BinaryOrder

/-! # The costed output is an optimal bump vector in row-major order -/
namespace HasseJump.Binary
open HasseTreedepth Param Finset

def pairs (n : ℕ) := (List.finRange n).product (List.finRange n)
variable {n : ℕ}
def indices (e : Fin n × Fin n) : Edge := (e.1.val, e.2.val)
def scores (n : ℕ) (r : Matrix) (e : Fin n × Fin n) := value (weight r (indices e))

private theorem pairs_map (n : ℕ) : (pairs n).map indices = decisions n := by
  have hv : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  unfold pairs decisions
  rw [← hv]
  simp only [List.map_map, List.product, List.map_flatMap, List.flatMap_map, Function.comp_def, indices]

private theorem read_cell (r : Matrix) (i j : Fin n) :
    value (weight (tagged n r) (i.val,j.val)) =
      refineWeights (scores n r) (pairs n) (i,j) := by
  unfold weight tagged
  have cell {A : Type} (f : ℕ → A) (z : A) (k : Fin n) :
      ((List.range n).map f).getD k.val z = f k.val := by
    rw [getD_of_lt _ (by simp), List.getElem_map, List.getElem_range]
  rw [cell _ _ i, cell _ _ j]
  rw [← pairs_map]
  have h : Function.Injective (@indices n) := fun _ _ he =>
    Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  change value (tag _ (indices (i,j)) (weight r (indices (i,j)))) = _
  unfold tag
  simp only [List.map_map, Function.comp_def, h.eq_iff]
  exact congrFun (value_tag (weight r ∘ indices) (pairs n)) (i,j)

private theorem node_map (r : Matrix) (P : PosetCode) (U : ℕ → List State)
    (a : List (Fin P.N)) (v : Fin P.N) (cs : List Table) :
    weightedNodeTab (value ∘ weight (tagged P.N r)) U (entry (coverRows P))
      (a.map Fin.val) v.val cs =
    weightedNodeTab (refineWeights (scores P.N r) (pairs P.N)) U (coversB P.rel) a v cs := by
  unfold weightedNodeTab weightedArcsFold
  rw [show a.map Fin.val ++ [v.val] = (a ++ [v]).map Fin.val by simp]
  simp only [List.length_map, getD_map_default, entry_coverRows, Function.comp_apply, read_cell]

private theorem transfer (r : Matrix) (P : PosetCode) (S : Schedule (Fin P.N))
    (v : Fin P.N) (U : ℕ → List State)
    (hu : ∀ p ∈ S, U (p.2.length+1) = allStates (p.2.length+1)) :
    weightedRun (value ∘ weight (tagged P.N r)) U (entry (coverRows P)) v.val (mapS Fin.val S) =
    weightedRun (refineWeights (scores P.N r) (pairs P.N)) allStates (coversB P.rel) v S := by
  have hs : weightedStore (value ∘ weight (tagged P.N r)) U (entry (coverRows P))
      v.val (mapS Fin.val S) =
      weightedStore (refineWeights (scores P.N r) (pairs P.N)) allStates (coversB P.rel) v S := by
    unfold weightedStore
    rw [show (mapS Fin.val S).length = S.length from List.length_map _]
    refine List.foldl_ext _ _ _ fun st i hi => ?_
    have hp : S.getD i (v, []) ∈ S := by
      rw [getD_of_lt _ (List.mem_range.mp hi)]
      exact List.getElem_mem _
    simp only [getD_mapS, isChild_map Fin.val_injective, node_map]
    simp only [weightedNodeTab, hu _ hp]
  unfold weightedRun
  rw [hs, show (mapS Fin.val S).length = S.length from List.length_map _]
  simp only [getD_mapS, List.length_map]

theorem answer_correct (x : Job) :
    let P := x.1.val.1.code
    ∃ u ∈ exts P.rel univ, answer x =
      ((pairs P.N).map fun e => selOf P.rel (posUnder u) e.1 e.2) ∧
      ∀ z ∈ exts P.rel univ, bumpWeight P.rel (scores P.N x.2) z ≤
        bumpWeight P.rel (scores P.N x.2) u := by
  let P := x.1.val.1.code
  have : IsStrictOrder _ P.rel := x.1.val.1.isPoset
  by_cases hn : 0 < P.N
  · obtain ⟨p,S,hs,he,hc⟩ := x.1.property
    let v : Fin P.N := ⟨0,hn⟩
    let q := (prepareOrder x.1).val
    let U := fun b => (univOf q).getD b []
    have hu : ∀ a ∈ S, U (a.2.length+1) = allStates (a.2.length+1) := by
      intro a ha
      have hm : (a.1.val, a.2.map Fin.val) ∈ q.2 := by
        change _ ∈ x.1.val.2
        rw [he, mapS]
        exact List.mem_map_of_mem ha
      have hd : (a.2.map Fin.val).length ≤ depth q :=
        le_maxList_of_mem (List.mem_map_of_mem (f := fun b : ℕ × List ℕ => b.2.length) hm)
      rw [List.length_map] at hd
      unfold U univOf
      rw [getD_of_lt _ (by simp; omega), List.getElem_map, List.getElem_range]
    obtain ⟨u,hu',eq,hb⟩ := weightedRun_optimal (refineWeights (scores P.N x.2) (pairs P.N)) hc hs v
    refine ⟨u,hu',?_,fun z hz => weight_priority _ _ _ _ ((hb z hz).trans_eq eq)⟩
    change takeB (decisions P.N).length
      (compute (weight (tagged P.N x.2)) U (entry (coverRows P)) v.val x.1.val.2) = _
    rw [he, ← pairs_map, List.length_map]
    apply extract (scores P.N x.2)
    rw [value_compute, transfer x.2 P S v U hu, eq]
  · obtain ⟨u,hu,_,hb,_⟩ := weighted_optimum P.rel (scores P.N x.2)
    refine ⟨u,hu,?_,hb⟩
    have h : P.N = 0 := by omega
    have empty (k : ℕ) (hk : k = 0) : pairs k = [] := by subst k; rfl
    have he := empty P.N h
    change takeB (decisions P.N).length _ = (pairs P.N).map _
    rw [he, show (decisions P.N).length = 0 by rw [h]; rfl]
    rfl

end HasseJump.Binary
