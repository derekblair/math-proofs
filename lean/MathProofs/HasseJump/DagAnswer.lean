import MathProofs.HasseJump.DagCompile
import MathProofs.HasseJump.DagReach
import MathProofs.HasseJump.ExtremaBounds

/-! # Histograms and jump numbers from directed acyclic presentations

The only inputs to the reduction are the vertex listing and the syntax.
The hypotheses certify the input, including the absence of directed cycles.
-/

namespace HasseJump.Clique.Dag
open HasseTreedepth Param Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V]

def fromTerm (xs : List V) (t : Term V K) : Term V (Label K) :=
  assemble xs (fun x y => path xs t x y = true) t false

variable {xs : List V} {t : Term V K}

theorem fromTerm_correct (all : ∀ x, x ∈ xs) (valid : t.Valid)
    (full : ∀ x, x ∈ t.verts) (acyclic : ∀ x, ¬ Relation.TransGen (t.edge true) x x) :
    (fromTerm xs t).Presents true (Covers (fun x y => path xs t x y = true)) ∧
    (fromTerm xs t).Presents false (und (Covers (fun x y => path xs t x y = true))) := by
  letI := strict all t acyclic
  exact reduce_correct (lt := fun x y => path xs t x y = true) (t := t) all
    (path_iff all t) ⟨valid,full,fun _ _ => Iff.rfl⟩

theorem fromTerm_size [Fintype K] (xs : List V) (t : Term V K) :
    (fromTerm xs t).nodes ≤ t.nodes * (min xs.length (width (Fintype.card K)) + 1)^2 ∧
    cuts (fromTerm xs t) = cuts t ∧ (Linear t → Linear (fromTerm xs t)) := by
  unfold fromTerm
  rw [← label_card K]
  exact ⟨assemble_nodes _ _ _ _,assemble_cuts _ _ _ _,fun h => assemble_linear _ _ h _⟩

open scoped Classical

theorem answers (all : ∀ x, x ∈ xs) (valid : t.Valid) (full : ∀ x, x ∈ t.verts)
    (acyclic : ∀ x, ¬ Relation.TransGen (t.edge true) x x) :
    let lt := fun x y => path xs t x y = true
    Extrema.best (fromTerm xs t) = maxBumps (R := lt) univ ∧
    Extrema.jumps (fromTerm xs t) = Fintype.card V - 1 - maxBumps (R := lt) univ ∧
    ∀ j, Extrema.histogram (fromTerm xs t) j =
      ((univ.filter fun S : Sheets.Arcs V => Feasible (coversB lt) S ∧ cardRel S = j).card : ℤ) := by
  letI := strict all t acyclic
  have h := (fromTerm_correct all valid full acyclic).1
  exact ⟨Extrema.best_eq h,by rw [Extrema.jumps,Extrema.best_eq h],Extrema.histogram_eq h⟩

omit [DecidableEq V] [Fintype V] in
theorem coded {P : Poset} {u : Term (Fin P.code.N) K} (valid : u.Valid)
    (full : ∀ x, x ∈ u.verts)
    (reach : ∀ x y, P.code.rel x y ↔ Relation.TransGen (u.edge true) x y) :
    Extrema.jumps (fromTerm (List.finRange P.code.N) u) = jumpNumber P := by
  have all : ∀ x, x ∈ List.finRange P.code.N := by simp
  have ord : IsStrictOrder _ P.code.rel := P.isPoset
  have ac : ∀ x, ¬ Relation.TransGen (u.edge true) x x :=
    fun x p => irrefl_of P.code.rel x ((reach x x).mpr p)
  have h := (fromTerm_correct all valid full ac).1
  have eq : (fun x y => path (List.finRange P.code.N) u x y = true) = P.code.rel :=
    funext fun x => funext fun y => propext ((path_iff all u x y).trans (reach x y).symm)
  rw [eq] at h
  exact Extrema.jump_eq (P := P) h

theorem rows [Fintype K] [Nonempty K] [Nonempty V] (u : Term V (Label K))
    (F : Extrema.Later (Label K)) (s : Bool) :
    (Extrema.table u F s).length ≤ Extrema.capacity (Fintype.card V) (width (Fintype.card K)) := by
  rw [← label_card K]
  exact Extrema.table_length u F s

end HasseJump.Clique.Dag
