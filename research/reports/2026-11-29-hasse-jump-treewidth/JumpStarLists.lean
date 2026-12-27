import JumpStarGraph

/-! # Enumerating the injectors and both orientations of graph edges -/

namespace JumpStar.Matrix
open HasseTreedepth Param HasseStarForest CliqueNetwork PartiteClique

abbrev Pairs := List (ℕ × ℕ)
abbrev Tables := ℕ × ℕ × Pairs × Pairs

def pairs (k : ℕ) : Pairs :=
  ((List.range k).product (List.range k)).filter fun ij => decide (ij.1 < ij.2)

def arcs (n : ℕ) (a : List (List Bool)) : Pairs :=
  ((List.range n).product (List.range n)).filter fun xy =>
    !decide (xy.1 = xy.2) &&
      ((a.getD xy.1 []).getD xy.2 false || (a.getD xy.2 []).getD xy.1 false)

def tables (q : ℕ × GraphCode) : Tables :=
  (q.1,q.2.m,pairs q.1,arcs q.2.m (rowsOf q.2.adj))

theorem pts_tables {M : CostModel} : PTS M tables := by
  have data : PTS M fun q : ℕ × GraphCode => (q.1,q.2.toData) := PTS.ident.recode fun _ => rfl
  have build : PTS M fun q : ℕ × ℕ × List (List Bool) =>
      (q.1,q.2.1,pairs q.1,arcs q.2.1 q.2.2) := by
    unfold pairs arcs
    pts
  exact data.comp build

variable (g : GraphCode) (k : ℕ)

def indices {n : ℕ} (x : Fin n × Fin n) := (x.1.val,x.2.val)

theorem pair_list :
    (FinEnum.toList (Pair k)).map (fun p => indices p.val) = pairs k := by
  rw [FinEnum.toList_subtype]
  refine (List.map_filterMap_dite _ (fun p : Fin k × Fin k => p.1 < p.2) indices).trans ?_
  rw [pairs,← List.map_coe_finRange_eq_range,List.map_product,List.filter_map,
    FinEnum.toList_prod,FinEnum.toList_fin]
  rfl

abbrev Arc := {p : Fin g.m × Fin g.m // g.graph.Adj p.1 p.2}

theorem arc_list :
    (FinEnum.toList (Arc g)).map (fun e => indices e.val) = arcs g.m (rowsOf g.adj) := by
  rw [FinEnum.toList_subtype]
  refine (List.map_filterMap_dite _ (fun p : Fin g.m × Fin g.m => g.graph.Adj p.1 p.2)
    indices).trans ?_
  rw [arcs,← List.map_coe_finRange_eq_range,List.map_product,List.filter_map,
    FinEnum.toList_prod,FinEnum.toList_fin]
  congr 1
  refine List.filter_congr fun x _ => ?_
  rw [Bool.eq_iff_iff,decide_eq_true_iff]
  simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,getD_rowsOf]
  simp [GraphCode.graph,Fin.val_inj]

variable {k} (hk : 2 ≤ k)

theorem pair_length : (pairs k).length = (net g hk).m := by
  rw [← pair_list,List.length_map]
  exact length_toList (Pair k)

theorem pair_at (a : Fin (net g hk).m) :
    (pairs k).getD a.val (0,0) =
      ((leftC (net g hk).sh a).val,(rightC (net g hk).sh a).val) := by
  have h : a.val < (pairs k).length := by rw [pair_length g hk]; exact a.isLt
  rw [List.getD_eq_getElem _ _ h]
  simp only [← pair_list,FinEnum.toList,List.getElem_map,List.getElem_finRange]
  rfl

#print axioms Pairs
#print axioms Tables
#print axioms pairs
#print axioms arcs
#print axioms tables
#print axioms pts_tables
#print axioms indices
#print axioms pair_list
#print axioms Arc
#print axioms arc_list
#print axioms pair_length
#print axioms pair_at
end JumpStar.Matrix
