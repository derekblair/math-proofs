import MathProofs.HasseJump.CountingClip

/-! # Restoring the full written charge for minimum-jump digits

The new question list has the same length, order and answer vector.
It may differ from the prescribed list at positions that exceed the
computed bound. This normalization works in every cost model.
-/

namespace HasseJump.WeightedCNF.CallTable
open HasseTreedepth Param CountingPosition.Flat
open WordTable (fixed)

variable {M : CostModel} {P : Problem} {qs : P.base.I → List target.I}

theorem normalize (r : CallTable M P target qs) :
    WordTable M P target (fun x => (qs x).map clip) := by
  obtain ⟨_,run,c,d,h⟩ := clip_time (M := M)
  have fast : FPTComputable M target.toParameterized clip := ⟨_,run,fun _ => c,d,h⟩
  have small : FPTBound target.toParameterized (fun q => csize (clip q)) :=
    ⟨fun _ => 16,2,clip_code⟩
  obtain ⟨_,step,time⟩ := r.map_cost fast
  obtain ⟨_,ask,ht⟩ := r.generate
  obtain ⟨f,e,lim⟩ := sum_time (sum_time (r.sum_cost small) r.count) (fixed _ 1)
  have written (x : P.base.I) :
      csize ((qs x).map clip) ≤ f (P.base.param x) * (P.base.size x+1)^e := by
    erw [csize_list,List.length_map,List.map_map]
    exact lim x
  obtain ⟨b,param⟩ := r.parameter
  obtain ⟨read,u,correct,finish,hu⟩ := r.decode
  refine ⟨⟨_,M.comp ask step,sum_time ht time⟩,⟨f,e,written⟩,⟨b,?_⟩,
    ⟨f,e,fun x q hq => (target_size q).trans ((csize_le_of_mem hq).trans (written x))⟩,
    read,u,?_,finish,hu⟩
  · intro x q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact param x a ha
  · intro x
    have eq : ((qs x).map clip).map target.answer = (qs x).map target.answer := by
      erw [List.map_map]
      exact List.map_congr_left fun q _ => clip_answer q
    erw [eq]
    exact correct x

theorem positions_iff :
    (∃ qs, CallTable M P target qs) ↔ (∃ qs, WordTable M P target qs) :=
  ⟨fun ⟨_,r⟩ => ⟨_,r.normalize⟩,fun ⟨_,r⟩ => ⟨_,r.calls⟩⟩

end HasseJump.WeightedCNF.CallTable
