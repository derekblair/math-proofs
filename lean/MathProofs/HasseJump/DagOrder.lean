import MathProofs.HasseJump.DagArcs
import MathProofs.HasseJump.DagAnswer
import MathProofs.HasseJump.StrictPath

/-! # Computing the strict path matrix from the supplied tape

The flood may wait, but the first edge is compulsory. The diagonal
therefore tests acyclicity even on a presentation with redundant links.
-/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param Refinement

def reachable (g : Tape) (n x y : ℕ) :=
  StrictPath.cell (edge g) n x y

def matrix (q : Source) : PosetCode :=
  ⟨q.2.1,fun x y => reachable (arcs q.2.2) q.2.1 x.val y.val⟩

def acyclic (q : Source) :=
  (List.range q.2.1).all fun i => !(reachable (arcs q.2.2) q.2.1 i i)

variable {n k : ℕ} {t : Term (Fin n) (Fin k)}

theorem matrix_path (ok : t.Valid) (full : ∀ x, x ∈ t.verts) (x y : Fin n) :
    (matrix (source t)).lt x y = Dag.path (List.finRange n) t x y := by
  apply Bool.eq_iff_iff.mpr
  have same : (fun i j : Fin n => edge (arcs (named t)) i.val j.val = true) = t.edge true :=
    funext fun i => funext fun j => propext (edge_iff ok full i j)
  change (StrictPath.matrix (edge (arcs (named t))) n).rel x y ↔ _
  rw [StrictPath.matrix_rel,same]
  exact (Dag.path_iff (by simp) t x y).symm

theorem matrix_rel (ok : t.Valid) (full : ∀ x, x ∈ t.verts) (x y : Fin n) :
    (matrix (source t)).rel x y ↔ Relation.TransGen (t.edge true) x y := by
  change (matrix (source t)).lt x y = true ↔ _
  rw [matrix_path ok full]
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
  exact StrictPath.pts_cell (R := fun a => edge (G a))
    (pts_edge (pts_up g) PTS.snd.fst' PTS.snd.snd') n x y

theorem pts_matrix : PTS M matrix := by
  have n : PTS M fun q : Source => q.2.1 := PTS.snd.fst'
  have g : PTS M fun q : Source => arcs q.2.2 := PTS.snd.snd'.comp pts_arcs
  exact StrictPath.pts_matrix (R := fun q : Source => edge (arcs q.2.2))
    (pts_edge (pts_up g) PTS.snd.fst' PTS.snd.snd') n

theorem pts_acyclic : PTS M acyclic := by
  have n : PTS M fun q : Source => q.2.1 := PTS.snd.fst'
  have g : PTS M fun q : Source => arcs q.2.2 := PTS.snd.snd'.comp pts_arcs
  exact pts_allB (F := fun q : Source × ℕ => !(reachable (arcs q.1.2.2) q.1.2.1 q.2 q.2))
    (PTS.range' n) (pts_reachable (pts_up g) (pts_up n) PTS.snd PTS.snd).not'

end HasseJump.Clique.Slots.Syntax.Shortcut
