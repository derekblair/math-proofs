import MathProofs.HasseJump.CountCatalogTime
import MathProofs.HasseJump.CountWindowTipCost
import MathProofs.HasseJump.CountWindowJoinCost
import MathProofs.HasseJump.CountEmissionSpec
import MathProofs.HasseJump.CountEmissionCost

/-! # Emitting a full score window from the binary sheets

The numerical traversal supplies the bags and routing only. No witness
for the selection or for its score is needed. Each comparison code in
the full state universe already comes from a labeling of the bag.
-/

namespace HasseJump.CountProgram.Window.Catalog
open HasseTreedepth Param
open Sheets (Arcs keyList keyList_nodup selected selected_sound window_span)
open Targets (Source Weights signed number)

private def emptyKey : Key := (⟨[],[],[]⟩,[],[])

def emitProgram : Emitter := fun q =>
  let input := Scores.input q.1
  Postorder.emitAll emptyKey (leafLine input.1 input.2) joinLine q.2

section
variable {n : ℕ} (H : Finset ℤ)

/-- A valid comparison code is sufficient, even if the two bit vectors
are incompatible or the requested score cannot occur. -/
theorem row_code (b : List (Fin n)) (nd : b.Nodup) (x : Key)
    (mem : decode x ∈ keyList b.length H) :
    ∃ f : Fin n → ℕ, x.1.g = codeL b f := by
  rw [decode,keyList,List.mem_dedup] at mem
  have state : x.1 ∈ allStates b.length := (List.mem_product.mp mem).1
  obtain ⟨f,h⟩ := exists_codeL b nd ((mem_allStates _ _).mp state).1
  exact ⟨f,h.symm⟩

private theorem describe_schedule (s : Frontier.Schedule (Fin n)) (E : Arcs (Fin n)) :
    schedule H s E = Postorder.descriptions (rows H) s E := by
  induction s generalizing E with
  | tip b => rfl
  | fork b ls l r il ir =>
    simp only [schedule,Postorder.descriptions,il,ir,rows,Frontier.Schedule.root]

theorem validRows (w : Weights) :
    Postorder.Valid decode (leafLine n w) joinLine (signed n w) (rows H) := by
  refine ⟨fun s _ => keyList_nodup s.root.length H,?_,?_⟩
  · intro b E nd sub _ x mem
    obtain ⟨g,code⟩ := row_code H b nd x mem
    exact leafLine_eq w E b nd sub x code
  · intro b ls l r E nd _ xs ys rs ts i j left right x mem
    obtain ⟨g,code⟩ := row_code H b nd x mem
    exact joinLine_eq (number n) b l.root (signed n w) r.root xs ys rs ts i j
      left right nd x code

end

theorem emitProgram_eq : CorrectEmitter emitProgram := by
  intro s
  let w := Scores.erase s.1 s.2
  let v := signed s.1.code.N w
  have sound := selected_sound s.1 (fun _ _ => True) v _ (window_span v)
  have ready := sound.ready (coversB s.1.code.rel)
    (fun _ _ e => ⟨Finset.mem_univ _,Finset.mem_univ _,of_decide_eq_true e⟩)
  have h := (generate_eq s).2
  rw [describe_schedule] at h
  rw [← Scores.erase_eq]
  exact Postorder.emitAll_eq emptyKey decode (leafLine s.1.code.N w) joinLine
    (validRows (windowOf s) w) (selected s.1) (coversB s.1.code.rel) ready (generate s).2 h

variable {M : CostModel}

private abbrev Step := (Scores.Input × Postorder.Action Key) × Key

private theorem pts_instruction : PTS M fun q : Step =>
    Postorder.instruction emptyKey (leafLine q.1.1.1 q.1.1.2) joinLine q.1.2 q.2 := by
  have u : PTS M fun q : Step => q.1.2 := PTS.fst.snd'
  have t := u.fst'.snd'
  have l := u.snd'.fst'
  have r := u.snd'.snd'
  have leaf := (PTS.fst.fst'.fst'.pair (PTS.fst.fst'.snd'.pair
    (t.snd'.fst'.pair (t.snd'.snd'.fst'.pair PTS.snd)))).comp pts_leafLine
  have fork := pts_joinLine t.snd'.snd'.fst' l.snd'.snd'.snd'.fst' r.snd'.snd'.snd'.fst'
    (Postorder.pts_labelRows emptyKey l.fst' l.snd'.snd'.snd'.snd')
    (Postorder.pts_labelRows emptyKey r.fst' r.snd'.snd'.snd'.snd') PTS.snd
  exact PTS.cond' t.fst' leaf fork

/-- Polynomial on arbitrary supplied sheets. Agreement with the recursive
compiler is required only on the sheets read from a valid order. -/
theorem pts_emitProgram : PTS M emitProgram := by
  have src : PTS M fun q : Source × List Sheet => Scores.input q.1 :=
    PTS.fst.comp Scores.pts_input
  exact (src.pair PTS.snd).comp (Postorder.pts_emitAll emptyKey
    (fun i : Scores.Input => leafLine i.1 i.2) joinLine pts_instruction)

end HasseJump.CountProgram.Window.Catalog
