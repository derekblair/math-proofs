import MathProofs.HasseJump.ThinPath
import MathProofs.HasseJump.LinearSweep

/-! # The height-two query with a supplied linear expression

The constructor takes any enumeration of the vertices and any injection
numbering the arcs. The existence theorem instantiates both abstractly.
-/

namespace HasseJump.Thin
open Finset HasseTreedepth SixCycle Clique

abbrev Palette (q : ℕ) := Option (Keys (Names q))

-- Resolve equality on the two banks before instantiating K with the
-- nested sums of row and separator names. Sweep uses this same instance.
scoped instance keysDecidableEq (K : Type) [DecidableEq K] : DecidableEq (Keys K) :=
  inferInstance

theorem card_palette (q : ℕ) : Fintype.card (Palette q) = 8*q+7 := by
  refine (Fintype.card_option (α := Keys (Names q))).trans ?_
  rw [card_keys,card_names]
  omega

variable {q m : ℕ} (I : Input q m)

def expression {n : ℕ} (num : ↥((graph I).arcs) ↪ Fin n)
    (l : List (Vertex (graph I))) : Term (Vertex (graph I)) (Palette q) :=
  Sweep.emit (layout (graph I) (source q m) num) (rel (graph I)) l

theorem expression_spec {n : ℕ} (num : ↥((graph I).arcs) ↪ Fin n)
    (l : List (Vertex (graph I))) (nd : l.Nodup) (all : ∀ x, x ∈ l) :
    let t := expression I num l
    Clique.Linear t ∧ t.nodes ≤ (l.length+1)^2 ∧
      t.Presents true (Covers (rel (graph I))) ∧
      t.Presents false (HasseAdj (rel (graph I))) := by
  have meet := layout_rel (graph I) (source q m) num (source_graph I)
  obtain ⟨lin,len,d,u⟩ := Sweep.emit_spec _ (rel (graph I)) meet
    (liftIrrefl (cross (graph I))) l nd all
  have cov (x y : Vertex (graph I)) : rel (graph I) x y ↔ Covers (rel (graph I)) x y :=
    (covers_lift (cross (graph I))).symm
  exact ⟨lin,len,⟨d.1,d.2.1,fun x y => (d.2.2 x y).trans (cov x y)⟩,
    u.1,u.2.1,fun x y => (u.2.2 x y).trans (or_congr (cov x y) (cov y x))⟩

/-- One query suffices for the two interpretations of the expression.
The same target also has small pathwidth and treewidth. -/
theorem reduction :
    HeightLE (rel (graph I)) 2 ∧
    TreewidthLE (HasseAdj (rel (graph I))) (8*q+1) ∧
    PathwidthLE (HasseAdj (rel (graph I))) (8*q+5) ∧
    (Hits I ↔ maxBumps (R := rel (graph I)) univ = quota q m + 2 * (graph I).arcs.card) ∧
    ∃ t : Term (Vertex (graph I)) (Palette q),
      Clique.Linear t ∧ t.nodes ≤ (Fintype.card (Vertex (graph I))+1)^2 ∧
      t.Presents true (Covers (rel (graph I))) ∧
      t.Presents false (HasseAdj (rel (graph I))) := by
  let num := (Fintype.equivFin ↥((graph I).arcs)).toEmbedding
  let l := (univ : Finset (Vertex (graph I))).toList
  have h := expression_spec I num l (nodup_toList _) (fun x => mem_toList.mpr (mem_univ x))
  have len : l.length = Fintype.card (Vertex (graph I)) := by simp [l]
  exact ⟨height _,target_tree I,target_path I,hits_iff_bumps I,expression I num l,h.1,
    h.2.1.trans_eq (by rw [len]),h.2.2⟩

end HasseJump.Thin
