import MathProofs.HasseJump.WeightedOutput
import MathProofs.HasseJump.AnnotationMasks

/-! # Ranking and retrieving the selected matrix

Read the matrix of required arcs, not the extra bumps of its realizing
extension. Round trips compare relations and numerical index values,
so padding with redundant binary digits is harmless.
-/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open Binary (Word)
open SignedDecisions (winners mem_winners)
open Sparse.Circuit (Packet index)
open HasseTreedepth Param

def number (q : Packet × List (List ℕ) × Word) : Word :=
  (index q.1 0 false (scan q.2.1 q.2.2)).2

theorem pts_number {M : CostModel} : PTS M number :=
  ((PTS.fst.pair ((PTS.const false).pair (PTS.snd.comp pts_scan))).comp pts_index).snd'

theorem number_time (M : CostModel) :
    After M (fun q : Packet × List (List ℕ) × Word => number q) :=
  after_packet pts_number

variable {K : Type} [DecidableEq K] [Fintype K] {ks : List K}
  {p : Poset} {t : Term (Fin p.code.N) K} {xs : List (Fin p.code.N)}
  {D : Fin p.code.N → Fin p.code.N → Prop}

theorem number_output (all : ∀ x, x ∈ xs) (colors : ∀ i, i ∈ ks)
    (term : t.Presents true D) (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y)
    (w : Fin p.code.N × Fin p.code.N → ℤ) (i : Word)
    (hi : Binary.value i < (winners w p.code.rel).card) :
    let q := prepare xs ks w t
    let addr := offsets (List.finRange p.code.N) ks.length t
    let bits := (output (q,p.code,addr,i)).1
    Slots.Machine.relation p.code.N bits ∈ winners w p.code.rel ∧
      Binary.value (number (q,masks ks t,bits)) = Binary.value i := by
  obtain ⟨S,win,rank,read,_⟩ := output_spec (p := p) all colors term reach w i hi
  dsimp only
  rw [number,scan_eq,read]
  exact ⟨win,rank⟩

theorem output_number (all : ∀ x, x ∈ xs) (colors : ∀ i, i ∈ ks)
    (term : t.Presents true D) (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y)
    (w : Fin p.code.N × Fin p.code.N → ℤ) (bits : Word)
    (win : Slots.Machine.relation p.code.N bits ∈ winners w p.code.rel) :
    let q := prepare xs ks w t
    let addr := offsets (List.finRange p.code.N) ks.length t
    let i := number (q,masks ks t,bits)
    Binary.value i < (winners w p.code.rel).card ∧
      Slots.Machine.relation p.code.N (output (q,p.code,addr,i)).1 =
        Slots.Machine.relation p.code.N bits := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  have ok := ((mem_winners w p.code.rel _).mp win).1
  obtain ⟨bound,word⟩ := (inverse all colors term reach w).1 _ win
  dsimp only
  rw [number,scan_eq]
  refine ⟨bound,?_⟩
  dsimp only [output]
  dsimp only at word
  rw [word,project_eq ks ok _ term.2.1]
  exact Slots.Machine.run_flags p.code ok

end HasseJump.Clique.Verifier.Weighted.Ties
