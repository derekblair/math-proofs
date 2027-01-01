import MathProofs.HasseJump.PathBagsCost
import MathProofs.HasseJump.ThinFeedback

/-! # Supplying the path decomposition to the jump solver -/

namespace HasseJump.Thin
open HasseTreedepth Param SixCycle

abbrev WithPath := {z : ShortOrder × PathBags.Bags //
  PathBags.Valid (HasseAdj z.1.val.code.rel) z.2}

instance : Code WithPath := Code.via Subtype.val Subtype.val_injective

namespace Grid

def endsAt (q m i : ℕ) := bif decide (i < 2*q+1) then m else setOfIndex q i

variable (x : Grid)

theorem endsAt_eq (v : Fin x.build.n) :
    endsAt x.raw.1 x.raw.2.1 v.val = x.intervals.hi v := by
  obtain ⟨a,rfl⟩ := x.labels.surjective v
  change endsAt x.raw.1 x.raw.2.1 _ = (source x.q x.m).hi (x.labels.symm (x.labels a))
  rw [Equiv.symm_apply_apply,endsAt]
  rcases a with a | ⟨c,r,b⟩
  · rw [core_test,Bool.cond_true] <;> rfl
  · rw [local_test,Bool.cond_false,set_local] <;> rfl

def stops := (List.range x.build.target.N).map
  (stopCode (begins x.raw.1) (endsAt x.raw.1 x.raw.2.1) x.build.raw)

theorem stops_eq (v : Fin x.build.target.N) :
    x.stops.getD v.val 0 = (x.build.windows x.intervals).hi v := by
  have h : v.val < (List.range x.build.target.N).length := by simp
  rw [stops,getD_map _ _ h,List.getElem_range]
  exact x.build.stopCode_eq x.intervals _ _ x.begins_eq x.endsAt_eq v

def bags := PathBags.emit x.build.target.N x.times x.stops

theorem bags_valid : PathBags.Valid (HasseAdj x.build.target.rel) x.bags := by
  refine PathBags.emit_valid (x.build.windows x.intervals) x.times_eq x.stops_eq ?_
    (by simp [times])
  have h := x.build.windows_support x.intervals x.supports
  rintro u v (e|e)
  · exact h u v e.1
  · exact (x.build.windows x.intervals).swap (h v u e.1)

theorem bags_width : PathBags.width x.bags ≤ 8*x.q+5 := by
  apply PathBags.emit_bound (x.build.windows x.intervals) x.times_eq x.stops_eq
  rw [card_keys,card_names]
  omega

theorem bags_length : x.bags.length ≤ (x.m+1)*(x.build.edges.length+1) := by
  have early (v : Fin x.build.n) : x.intervals.lo v ≤ x.m := by
    obtain ⟨a,rfl⟩ := x.labels.surjective v
    change (source x.q x.m).lo (x.labels.symm (x.labels a)) ≤ _
    rw [Equiv.symm_apply_apply]
    rcases a with a | ⟨c,r,b⟩
    · exact Nat.zero_le _
    · exact c.isLt.le
  have bound : maxList x.times ≤ x.m*(x.build.edges.length+1) + x.build.edges.length := by
    apply maxList_le
    intro i hi
    rw [times] at hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    let v : Fin x.build.target.N := ⟨j,List.mem_range.mp hj⟩
    exact (x.build.startCode_eq x.intervals _ x.begins_eq v).le.trans
      (x.build.window_start_le x.intervals early v)
  rw [bags,PathBags.emit,List.length_map,List.length_range,Nat.succ_mul]
  omega

theorem target_pathwidth : pathwidth (HasseAdj x.build.target.rel) ≤ 8*x.q+5 :=
  (Nat.sInf_le (s := {k | PathwidthLE (HasseAdj x.build.target.rel) k})
    x.bags_valid.path).trans x.bags_width

def withPath : WithPath := ⟨(x.build.reduce,x.bags),x.bags_valid⟩

end Grid
end HasseJump.Thin
