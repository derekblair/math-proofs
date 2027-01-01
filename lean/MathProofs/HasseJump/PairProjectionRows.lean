import MathProofs.HasseJump.PairProjectionCost

/-! # Plain queries and plain binary replies

Only the compressed order and deletion list leave the caller. A row
number identifies its local tag even when two questions coincide.
Missing words read as empty and surplus words are ignored.
-/

namespace HasseJump.PairProjection
open HasseTreedepth Param
open AnchorOrder (Batch)
open CountingEncode (word)

abbrev Words := List (List ℕ)

def questions (es : List Envelope) := es.map Prod.snd

noncomputable def replies (qs : List Uniform) : Words := qs.map (word ∘ countStars)

private noncomputable def blank : Envelope := send (Batch.tagged (0,0,0,0,[]) 2)

noncomputable def restore (z : List Envelope × Words) : Batch.Mail :=
  (List.range z.1.length).map fun i => ((z.1.getD i blank).1,z.2.getD i [])

theorem replies_eq (es : List Envelope) :
    replies (questions es) = (es.map receive).map Prod.snd := by
  simp only [replies,questions,List.map_map] <;> rfl

theorem replies_size (es : List Envelope) :
    csize (replies (questions es)) ≤ csize (es.map receive) := by
  rw [replies_eq]
  exact csize_map_le (fun a _ => csize_snd_le a)

theorem restore_eq (es : List Envelope) :
    restore (es,replies (questions es)) = es.map receive := by
  rw [replies_eq]
  change (List.range es.length).map
    (fun i => ((es.getD i blank).1,((es.map receive).map Prod.snd).getD i [])) = es.map receive
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  have h : i < es.length := by simpa only [List.length_map] using hi
  have hy : i < ((es.map receive).map Prod.snd).length := by simp only [List.length_map,h]
  rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ blank h,
    List.getD_eq_getElem _ [] hy]
  simp only [List.getElem_map,receive]

theorem pts_questions {M : CostModel} : PTS M questions := PTS.map' PTS.snd

theorem pts_restore {M : CostModel} : PTS M restore := by
  let Z := List Envelope × Words
  have e : PTS M fun z : Z × ℕ => z.1.1.getD z.2 blank :=
    PTS.getD' PTS.fst.fst' PTS.snd blank
  have y : PTS M fun z : Z × ℕ => z.1.2.getD z.2 [] :=
    PTS.getD' PTS.fst.snd' PTS.snd []
  exact PTS.map₂ (F := fun (z : Z) i => ((z.1.getD i blank).1,z.2.getD i []))
    (PTS.range' (PTS.length' PTS.fst)) (e.fst'.pair y)

end HasseJump.PairProjection
