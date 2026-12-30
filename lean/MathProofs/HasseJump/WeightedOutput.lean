import MathProofs.HasseJump.WeightedIndex
import MathProofs.HasseJump.WeightedPacketTime
import MathProofs.HasseJump.AnnotationProjection
import MathProofs.HasseJump.SlotCorrect

/-! # From a binary index to a selection matrix and a realizing extension

The numerical inputs are the prepared packet, the order matrix, the
positions of the leaf flags in numerical vertex order and an index.
The list need not have optimum signed weight on its actual bumps.
-/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open Binary (Word)
open SignedDecisions (winners mem_winners)
open Sparse.Circuit (Packet index)
open HasseTreedepth Param
open Frontier.Transfer (listBudget listBudget_bound)

abbrev Request := PosetCode × List ℕ × Word

def output (q : Packet × Request) : Word × List ℕ :=
  let bits := (index q.1 0 true q.2.2.2).1
  let square := Slots.Machine.run (q.2.1,project q.2.2.1 bits)
  (square,Refinement.finish q.2.1 square)

theorem pts_output {M : CostModel} : PTS M output := by
  have bits : PTS M fun q : Packet × Request => (index q.1 0 true q.2.2.2).1 :=
    ((PTS.fst.pair ((PTS.const true).pair PTS.snd.snd'.snd')).comp pts_index).fst'
  have flags : PTS M fun q : Packet × Request => project q.2.2.1 (index q.1 0 true q.2.2.2).1 :=
    PTS.map₂ (F := fun (q : Packet × Request) (i : ℕ) =>
      (index q.1 0 true q.2.2.2).1.getD i false) PTS.snd.snd'.fst'
      (PTS.getD' (pts_up bits) PTS.snd false)
  have square := (PTS.snd.fst'.pair flags).comp Slots.Machine.pts_run
  exact square.pair ((PTS.snd.fst'.pair square).comp Refinement.pts_finish)

theorem output_time (M : CostModel) :
    After M (fun q : Packet × Request => output q) :=
  after_packet pts_output

variable {K : Type} [DecidableEq K] {p : Poset} {t : Term (Fin p.code.N) K}

omit [DecidableEq K] in
theorem offset_size (term : ∀ x, x ∈ t.verts) (ks : List K) :
    csize (offsets (List.finRange p.code.N) ks.length t) ≤
      listBudget (2*p.code.N) (t.nodes * (2*ks.length*ks.length+2)) := by
  apply listBudget_bound
  · rw [offsets,List.length_map,Slots.questions_length,List.length_finRange]
  · intro i hi
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hi
    rw [csize_nat]
    exact Nat.le_trans (position_lt ks.length q.1 q.2 (term q.1)) (slots_le _ _)

variable [Fintype K] {ks : List K} {xs : List (Fin p.code.N)}
  {D : Fin p.code.N → Fin p.code.N → Prop}

theorem output_spec (all : ∀ x, x ∈ xs) (colors : ∀ i, i ∈ ks)
    (term : t.Presents true D) (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y)
    (w : Fin p.code.N × Fin p.code.N → ℤ) (i : Word)
    (hi : Binary.value i < (winners w p.code.rel).card) :
    let packet := prepare xs ks w t
    let addr := offsets (List.finRange p.code.N) ks.length t
    let out := output (packet,p.code,addr,i)
    ∃ S ∈ winners w p.code.rel,
      Binary.value (index packet 0 false (answers ks t S)).2 = Binary.value i ∧
      Slots.Machine.relation p.code.N out.1 = S ∧
      ∃ u ∈ exts p.code.rel Finset.univ, out.2 = u.map Fin.val ∧
        ∀ x y, S x y = true → selOf p.code.rel (posUnder u) x y = true := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  obtain ⟨S,win,rank,word⟩ := (inverse all colors term reach w).2 i hi
  have ok := ((mem_winners w p.code.rel S).mp win).1
  refine ⟨S,win,rank,?_⟩
  dsimp only at word
  dsimp only [output]
  rw [word,project_eq ks ok _ term.2.1]
  exact ⟨Slots.Machine.run_flags p.code ok,Slots.Machine.realize_flags p ok⟩

end HasseJump.Clique.Verifier.Weighted.Ties
