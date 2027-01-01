import HasseTileSelect
import HassePairedTags

/-! Select the j-th occurrence of any addressed path class in one
streaming pass. A hit locates an actual compiled step, and the first
miss gives the exact frequency, including zero for an absent class. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def pickTag (I : Input) (depth : ℕ) (f : PairedTag) (z j : ℕ) :=
  (observeTags I depth f (Picker.visit z) (.waiting 0 j)).acc.result

theorem pick_tag (I : Input) (depth : ℕ) (f : PairedTag) (z j : ℕ) :
    pickTag I depth f z j = (occurrences z 0 (tagLog I f))[j]? := by
  rw [pickTag,(observe_tags I depth f (Picker.visit z) (.waiting 0 j)).2.2,
    Picker.fold_eq,(tag_tiles I depth f).2]

theorem pick_miss (I : Input) (depth other : ℕ) (f : PairedTag) (z j : ℕ) :
    pickTag I depth f z j = none ↔ (tagCount I other f).acc.hits z ≤ j := by
  rw [pick_tag,List.getElem?_eq_none_iff,occurrences_length,(tag_count I other f).2.2.2.2]

/-- Every matching absolute position occurs at exactly one rank.
The converse excludes a wrong tag and any position past the end. -/
theorem pick_once (I : Input) (depth : ℕ) (f : PairedTag) (z pos : ℕ) :
    (∃! j, pickTag I depth f z j = some (pos,z)) ↔ (tagLog I f)[pos]? = some z := by
  have atPos := mem_marked (· == z) 0 pos z (tagLog I f)
  rw [Nat.zero_add] at atPos
  constructor
  · rintro ⟨j,hit,_⟩
    rw [pick_tag] at hit
    exact (atPos.mp (List.mem_of_getElem? hit)).1
  · intro code
    have mem := atPos.mpr ⟨code,by simp⟩
    obtain ⟨j,lt,hj⟩ := List.mem_iff_getElem.mp mem
    refine ⟨j,?_,?_⟩
    · change pickTag I depth f z j = some (pos,z)
      rw [pick_tag,occurrences,List.getElem?_eq_getElem lt,hj]
    · intro k other
      rw [pick_tag,occurrences] at other
      obtain ⟨_,hk⟩ := List.getElem?_eq_some_iff.mp other
      exact (marked_nodup (· == z) 0 (tagLog I f)).getElem_inj_iff.mp (hk.trans hj.symm)

theorem pick_compiled (I : Input) (depth other : ℕ) (f : PairedTag) (z j pos v : ℕ)
    (hit : pickTag I depth f z j = some (pos,v)) :
    v = z ∧ pos < pairedTicks I ∧ ∃ x,
      findShot pairedCode (pairedViews I other) pos = some x ∧
      CompiledAt I pos x ∧ f x.label x.result.2.2 = z := by
  rw [pick_tag] at hit
  have mem := List.mem_of_getElem? hit
  have atPos := mem_marked (· == z) 0 pos v (tagLog I f)
  rw [Nat.zero_add] at atPos
  obtain ⟨code,same⟩ := atPos.mp mem
  have eq : v = z := beq_iff_eq.mp same
  have lt := (List.getElem?_eq_some_iff.mp code).1
  rw [tagLog,List.length_map,(paired_log I).2] at lt
  obtain ⟨x,hx,step,_⟩ := view_compiled I other pos lt
  refine ⟨eq,lt,x,hx,step,?_⟩
  obtain ⟨l,w,rfl⟩ := findShot_exposed pairedCode hx
  rw [tagLog,List.getElem?_map,step.1,Option.map_some] at code
  have action := (expose_step pairedCode l w).2.1
  change f l (expose pairedCode l w).result.2.2 = z
  rw [← action]
  exact (Option.some.inj code).trans eq

/-- For any proposed violation tag, one miss at rank zero tests every
position, including the edge whose destination is the halted state. -/
theorem pick_absent (I : Input) (depth : ℕ) (f : PairedTag) (z : ℕ) :
    pickTag I depth f z 0 = none ↔ ∀ e ∈ pairedLog I, edgeTag pairedCode f e ≠ z := by
  rw [pick_miss I depth depth,(tag_count I depth f).2.2.2.2,tagLog,
    show ∀ n : ℕ, n ≤ 0 ↔ n = 0 by intro n; omega,
    List.length_eq_zero_iff,List.filter_eq_nil_iff]
  constructor
  · intro all e mem
    have ne := all _ (List.mem_map.mpr ⟨e,mem,rfl⟩)
    simpa using ne
  · intro all v mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    simpa using all e he

end HasseCounting.Stack.SampleSweep.Segment.Witness
