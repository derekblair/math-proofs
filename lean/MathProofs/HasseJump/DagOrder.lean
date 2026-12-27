import MathProofs.HasseJump.DagArcs
import MathProofs.HasseJump.DagAnswer
import MathProofs.HasseJump.RealizationCost

/-! # Computing the strict path matrix from the supplied tape

The flood may wait, but the first edge is compulsory. The diagonal
therefore tests acyclicity even on a presentation with redundant links.
-/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param Refinement

def reachable (g : Tape) (n x y : ℕ) :=
  (flood (fun i j => decide (i = j) || edge g i j) (List.range n) y).any (edge g x)

def matrix (q : Source) : PosetCode :=
  ⟨q.2.1,fun x y => reachable (arcs q.2.2) q.2.1 x.val y.val⟩

def acyclic (q : Source) :=
  (List.range q.2.1).all fun i => !(reachable (arcs q.2.2) q.2.1 i i)

variable {n k : ℕ} {t : Term (Fin n) (Fin k)}

private theorem map_flood (p : ℕ → ℕ → Bool) (l : List (Fin n)) (x : Fin n) :
    flood p (l.map Fin.val) x.val =
      (flood (fun a b => p a.val b.val) l x).map Fin.val := by
  unfold flood
  rw [List.foldl_map,show [x.val] = [x].map Fin.val from rfl]
  apply List.foldl_hom (List.map Fin.val)
  intro b _
  simp only [grow,List.filter_map,List.any_map,Function.comp_def]

theorem matrix_path (ok : t.Valid) (full : ∀ x, x ∈ t.verts) (x y : Fin n) :
    (matrix (source t)).lt x y = Dag.path (List.finRange n) t x y := by
  have e (i j : Fin n) :
      edge (arcs (named t)) i.val j.val = t.edgeBit true i j :=
    Bool.eq_iff_iff.mpr ((edge_iff ok full i j).trans (Term.edgeBit_iff _ _ _ _).symm)
  have same (i j : Fin n) : decide (i.val = j.val) = decide (i = j) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,Fin.val_inj]
  change reachable (arcs (named t)) n x.val y.val = _
  rw [reachable,← List.map_coe_finRange_eq_range,map_flood,List.any_map]
  simp only [Dag.path,Function.comp_def,same,e]

theorem matrix_rel (ok : t.Valid) (full : ∀ x, x ∈ t.verts) (x y : Fin n) :
    (matrix (source t)).rel x y ↔ Relation.TransGen (t.edge true) x y := by
  rw [PosetCode.rel,matrix_path ok full]
  exact Dag.path_iff (by simp) t x y

theorem acyclic_iff (ok : t.Valid) (full : ∀ x, x ∈ t.verts) :
    acyclic (source t) = true ↔ ∀ x, ¬ Relation.TransGen (t.edge true) x x := by
  rw [acyclic,List.all_eq_true]
  constructor
  · intro h x walk
    have test := h x.val (List.mem_range.mpr x.isLt)
    have hit : reachable (arcs (named t)) n x.val x.val = true :=
      (matrix_rel ok full x x).mpr walk
    change (!(reachable (arcs (named t)) n x.val x.val)) = true at test
    simp [hit] at test
  · intro h i hi
    let x : Fin n := ⟨i,List.mem_range.mp hi⟩
    have miss := mt (matrix_rel ok full x x).mp (h x)
    change (!(matrix (source t)).lt x x) = true
    rw [Bool.eq_false_iff.mpr miss] <;> rfl

structure Valid (t : Term (Fin n) (Fin k)) : Prop where
  parsed : t.Valid
  full : ∀ x, x ∈ t.verts
  dag : ∀ x, ¬ Relation.TransGen (t.edge true) x x

def order (h : Valid t) : Poset where
  code := matrix (source t)
  isPoset := by
    have reach := matrix_rel h.parsed h.full
    change IsStrictOrder _ (matrix (source t)).rel
    exact { irrefl := fun x p => h.dag x ((reach x x).mp p)
            trans := fun x y z p r =>
              (reach x z).mpr (Relation.TransGen.trans ((reach x y).mp p) ((reach y z).mp r)) }

variable {M : CostModel} {A : Type} [Code A] {G : A → Tape} {N X Y : A → ℕ}

theorem pts_reachable (g : PTS M G) (n : PTS M N) (x : PTS M X) (y : PTS M Y) :
    PTS M fun a => reachable (G a) (N a) (X a) (Y a) := by
  have hop : PTS M fun q : Args A =>
      decide (q.2.1 = q.2.2) || edge (G q.1) q.2.1 q.2.2 :=
    (PTS.eq' PTS.snd.fst' PTS.snd.snd').or' (pts_edge (pts_up g) PTS.snd.fst' PTS.snd.snd')
  have region := pts_flood (p := fun a i j => decide (i = j) || edge (G a) i j)
    hop (PTS.range' n) y
  exact pts_anyB region (pts_edge (pts_up g) (pts_up x) PTS.snd)

theorem pts_matrix : PTS M matrix := by
  have n : PTS M fun q : Source => q.2.1 := PTS.snd.fst'
  have g : PTS M fun q : Source => arcs q.2.2 := PTS.snd.snd'.comp pts_arcs
  have cell : PTS M fun q : Args Source =>
      reachable (arcs q.1.2.2) q.1.2.1 q.2.1 q.2.2 :=
    pts_reachable (pts_up g) (pts_up n) PTS.snd.fst' PTS.snd.snd'
  have rows := PTS.matrixOf (rel := fun q : Args Source =>
    reachable (arcs q.1.2.2) q.1.2.1 q.2.1 q.2.2) (PTS.range' n) cell.1
  refine rows.recode fun q => ?_
  change enc ((matrix q).N,rowsOf (matrix q).lt) =
    enc (Param.matrixOf (List.range q.2.1) (reachable (arcs q.2.2) q.2.1))
  rw [rowsOf_eq_range (matrix q).lt (reachable (arcs q.2.2) q.2.1) (fun _ _ => rfl),
    Param.matrixOf,List.length_range] <;> rfl

theorem pts_acyclic : PTS M acyclic := by
  have n : PTS M fun q : Source => q.2.1 := PTS.snd.fst'
  have g : PTS M fun q : Source => arcs q.2.2 := PTS.snd.snd'.comp pts_arcs
  exact pts_allB (F := fun q : Source × ℕ => !(reachable (arcs q.1.2.2) q.1.2.1 q.2 q.2))
    (PTS.range' n) (pts_reachable (pts_up g) (pts_up n) PTS.snd PTS.snd).not'

end HasseJump.Clique.Slots.Syntax.Shortcut
