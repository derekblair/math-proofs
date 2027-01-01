import MathProofs.HasseJump.DagTape

/-! # A named expression for the covers of the computed order -/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth
variable {n k : ℕ} {t : Term (Fin n) (Fin k)}

def reducedTerm (t : Term (Fin n) (Fin k)) :=
  Compiler.number index (Dag.assemble (List.finRange (matrix (source t)).N)
    (matrix (source t)).rel t false)

theorem translate_eq (h : Valid t) :
    translate (source t) = source (reducedTerm t) := by
  have : IsStrictOrder _ (matrix (source t)).rel := (order h).isPoset
  have input : t.Presents true (t.edge true) := ⟨h.parsed,h.full,fun _ _ => Iff.rfl⟩
  obtain ⟨_,_,eq⟩ := scan_term (P := matrix (source t))
    (matrix_rel h.parsed h.full) input.context false [] []
  change (Dag.width k,n,((Compiler.annotate (named t)).2.foldl
    (Orientation.writeBlock emit (config (matrix (source t)) k)) ([],[])).2) = _
  rw [Orientation.annotate_named h.parsed]
  refine (congrArg (fun p => (Dag.width k,n,p.2)) eq).trans ?_
  change (Dag.width k,n,encode Fin.val code (Dag.assemble (List.finRange (matrix (source t)).N)
    (matrix (source t)).rel t false)) =
    (Dag.width k,n,encode Fin.val Fin.val (reducedTerm t))
  rw [reducedTerm,Compiler.encode_number]
  rfl

theorem translated (h : Valid t) :
    (reducedTerm t).Presents true (Covers (order h).code.rel) := by
  have : IsStrictOrder _ (matrix (source t)).rel := (order h).isPoset
  have input : t.Presents true (t.edge true) := ⟨h.parsed,h.full,fun _ _ => Iff.rfl⟩
  have pres := Dag.reduce_correct (V := Fin (matrix (source t)).N)
    (lt := (matrix (source t)).rel) (xs := List.finRange (matrix (source t)).N) (by simp)
    (matrix_rel h.parsed h.full) input
  exact Compiler.number_presents index_injective pres.1

theorem translate_length (h : Valid t) :
    (translate (source t)).2.2.length ≤ t.nodes * (min n (Dag.width k)+1)^2 := by
  rw [translate_eq h]
  dsimp only [source,named,reducedTerm]
  rw [Compiler.encode_number,encode_length]
  have bound := Dag.assemble_nodes (List.finRange (matrix (source t)).N)
    (matrix (source t)).rel t false
  rw [List.length_finRange,Dag.label_card,Fintype.card_fin] at bound
  exact bound

end HasseJump.Clique.Slots.Syntax.Shortcut
