import MathProofs.HasseJump.ThinInput
import MathProofs.HasseJump.ThinExpression
import MathProofs.HasseJump.SixCycleLayoutCode

/-! # Table indices for the thin-set interval sweep

The copies of a local witness reuse their colours across sets. Only
the start time remembers which set the original witness belongs to.
-/

namespace HasseJump.Thin.Grid
open HasseTreedepth SixCycle

def name {q : ℕ} : Names q → ℕ
  | .inl a => core a
  | .inr (r,b) => 2*q+1 + 2*r.val + b.toNat

theorem name_lt {q : ℕ} (a : Names q) : name a < 4*q+1 := by
  rcases a with a | ⟨r,b⟩
  · have := core_lt a
    rw [name]
    omega
  · have := Bool.toNat_le b
    rw [name]
    omega

theorem name_injective {q : ℕ} : Function.Injective (name (q := q)) := by
  rintro (a | ⟨r,b⟩) (d | ⟨s,t⟩) h <;> simp only [name] at h
  · exact congrArg Sum.inl (core_injective h)
  · have := core_lt a
    omega
  · have := core_lt d
    omega
  · have := Bool.toNat_le b
    have := Bool.toNat_le t
    have rs : r = s := Fin.ext (by omega)
    have bits : b.toNat = t.toNat := by omega
    have bt : b = t := by cases t <;> simpa using bits
    rw [rs,bt]

def ink (q : ℕ) (a : Palette q) : Fin (8*q+7) :=
  ⟨pigment (4*q+1) name a,by
    have := pigment_lt (name_lt (q := q)) a
    omega⟩

theorem ink_injective (q : ℕ) : Function.Injective (ink q) :=
  fun _ _ h => pigment_injective (name_lt (q := q)) name_injective (congrArg Fin.val h)

def begins (q i : ℕ) := bif decide (i < 2*q+1) then 0 else setOfIndex q i

def reuse (q i : ℕ) :=
  bif decide (i < 2*q+1) then i else 2*q+1 + 2 * rowOfIndex q i + side q i

variable (x : Grid)

noncomputable def intervals := (source x.q x.m).pull x.labels.symm

theorem supports : x.intervals.Supports x.build.graph.underlying.Adj := by
  intro u v h
  obtain ⟨a,rfl⟩ := x.labels.surjective u
  obtain ⟨b,rfl⟩ := x.labels.surjective v
  change (source x.q x.m).Meets (x.labels.symm (x.labels a)) (x.labels.symm (x.labels b))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rcases h with h | h
  · exact source_step x.cells a b ((x.arc_iff a b).mp h)
  · exact (source x.q x.m).swap (source_step x.cells b a ((x.arc_iff b a).mp h))

theorem begins_eq (v : Fin x.build.n) : begins x.raw.1 v.val = x.intervals.lo v := by
  obtain ⟨a,rfl⟩ := x.labels.surjective v
  change begins x.raw.1 _ = (source x.q x.m).lo (x.labels.symm (x.labels a))
  rw [Equiv.symm_apply_apply,begins]
  rcases a with a | ⟨c,r,b⟩
  · rw [core_test,Bool.cond_true] <;> rfl
  · rw [local_test,Bool.cond_false,set_local] <;> rfl

theorem reuse_eq (v : Fin x.build.n) : reuse x.raw.1 v.val = name (x.intervals.key v) := by
  obtain ⟨a,rfl⟩ := x.labels.surjective v
  change reuse x.raw.1 _ = name ((source x.q x.m).key (x.labels.symm (x.labels a)))
  rw [Equiv.symm_apply_apply,reuse]
  rcases a with a | ⟨c,r,b⟩
  · rw [core_test,Bool.cond_true] <;> rfl
  · rw [local_test,Bool.cond_false,row_local,side_local] <;> rfl

def times := (List.range x.build.target.N).map (startCode (begins x.raw.1) x.build.raw)

def colours := (List.range x.build.target.N).map
  (colourCode (4*x.raw.1+1) (reuse x.raw.1) x.build.n)

theorem times_eq (v : Fin x.build.target.N) :
    x.times.getD v.val 0 = (x.build.windows x.intervals).lo v := by
  have h : v.val < (List.range x.build.target.N).length := by simp
  rw [times,getD_map _ _ h,List.getElem_range]
  exact x.build.startCode_eq x.intervals _ x.begins_eq v

theorem colours_eq (v : Fin x.build.target.N) :
    x.colours.getD v.val 0 =
      (ink x.q (some ((x.build.windows x.intervals).key v))).val := by
  have h : v.val < (List.range x.build.target.N).length := by simp
  rw [colours,getD_map _ _ h,List.getElem_range]
  exact x.build.colourCode_eq x.intervals (4*x.raw.1+1) name _ x.reuse_eq v

end HasseJump.Thin.Grid
