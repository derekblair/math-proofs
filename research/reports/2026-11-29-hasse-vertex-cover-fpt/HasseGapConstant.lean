import HasseGapFrequency
import HasseStreamWindows

/-! A frequency that fills a gap determines every word in that gap.
There is no assumption that the requested keys exhaust the alphabet.
In particular, a single reported bin would not suffice without the
comparison of its count against the entire interval length. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapFrequency
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def occurrences (I : Input) (r : ℕ × ℕ) (z : ℕ) :=
  ((((allCodes I).drop r.1).take (r.2-r.1)).filter (· == z)).length

variable {I : Input} {stop lo hi : ℕ} {xs : Issued.Ranges}

theorem survey_map (keys : List ℕ) (depth : ℕ) (fits : stop ≤ pairedTicks I)
    (order : Issued.Spaced 0 stop xs) :
    (survey I keys depth stop xs).2 = xs.map fun r => (r,bins keys (occurrences I r)) := by
  rw [(survey_spec I keys depth depth stop xs fits order).2,
    (Reissue.replay_spec I depth stop xs fits order).2,tabulate,Reissue.slices,List.map_map]
  refine List.map_congr_left fun r mem => ?_
  obtain ⟨_,pos,le⟩ := order.bounds mem
  change ((r.1,r.1+(((allCodes I).drop r.1).take (r.2-r.1)).length),
    bins keys (occurrences I r)) = (r,bins keys (occurrences I r))
  rw [List.length_take,List.length_drop,(capture_all I).2,min_eq_left (by omega),
    Nat.add_sub_of_le pos.le]

theorem full_iff (z a b : ℕ) (right : hi ≤ pairedTicks I) :
    occurrences I (lo,hi) z = hi-lo ↔
      Tandem.checkInterval I a b (fun _ => z) (lo,hi) = true := by
  let words := ((allCodes I).drop lo).take (hi-lo)
  have size : words.length = hi-lo := by
    simp only [words,List.length_take,List.length_drop,(capture_all I).2]
    omega
  rw [Tandem.check_interval]
  change (words.filter (· == z)).length = hi-lo ↔ _
  rw [← size,List.length_filter_eq_length_iff]
  constructor
  · intro each i left lt
    have hit : i-lo < words.length := by omega
    have eq : words[i-lo]? = some z := by
      rw [List.getElem?_eq_getElem hit,beq_iff_eq.mp (each _ (List.getElem_mem hit))]
    unfold words at eq
    rwa [List.getElem?_take_of_lt (show i-lo < hi-lo by omega),List.getElem?_drop,
      Nat.add_sub_of_le left] at eq
  · intro good w mem
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
    have hit := (List.getElem?_eq_getElem hj).trans (congrArg some eq)
    unfold words at hit
    rw [List.getElem?_take_of_lt (show j < hi-lo by omega),List.getElem?_drop,
      good (lo+j) (by omega) (by omega)] at hit
    exact beq_iff_eq.mpr (Option.some.inj hit).symm

theorem bin_iff (keys : List ℕ) (f : ℕ → ℕ) (z n : ℕ) :
    (z,n) ∈ bins keys f ↔ z ∈ keys ∧ f z = n ∧ 0 < n := by
  rw [bins,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨mem,pos⟩
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨hw,rfl,pos⟩
  · rintro ⟨mem,rfl,pos⟩
    exact ⟨List.mem_map.mpr ⟨z,mem,rfl⟩,pos⟩

/-- Read a positive full-length bin in the grouped table. This is
equivalent to individual agreement at arbitrary independent depths. -/
theorem constant_iff {keys : List ℕ} {z : ℕ} (key : z ∈ keys)
    (depth a b : ℕ) (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs)
    (hole : (lo,hi) ∈ xs) :
    (∃ row, ((lo,hi),row) ∈ (survey I keys depth stop xs).2 ∧ (z,hi-lo) ∈ row) ↔
      Tandem.checkInterval I a b (fun _ => z) (lo,hi) = true := by
  obtain ⟨_,pos,le⟩ := order.bounds hole
  have size : 0 < hi-lo := Nat.sub_pos_of_lt pos
  rw [survey_map keys depth fits order,← full_iff z a b (le.trans fits)]
  constructor
  · rintro ⟨row,mem,hit⟩
    obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ((bin_iff _ _ _ _).mp hit).2.1
  · intro eq
    exact ⟨_,List.mem_map.mpr ⟨_,hole,rfl⟩,(bin_iff _ _ _ _).mpr ⟨key,eq,size⟩⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapFrequency
