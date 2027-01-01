import MathProofs.HasseJump.AnchorReports

/-! # From a supplied transcript to the exact quotient

The time bound is evaluated on genuine replies. It uses the code size
of the original input and never the unary code size of a full count.
The machine itself takes ordinary pairs and is defined on all inputs.
-/

namespace HasseJump.AnchorOrder.Batch
open HasseTreedepth Param Arithmetic

abbrev Transcript := List (Tagged × ℕ)

theorem reduce_map (qs : List Tagged) :
    (qs.map answered).map reduceLine = qs.map report := by
  rw [List.map_map] <;> rfl

variable {M : CostModel}

theorem reduce_time :
    ∃ t, M.Runs (List.map reduceLine) t ∧
      PolyIn (fun qs : List Tagged => t (qs.map answered)) csize := by
  obtain ⟨u,step,pu⟩ := reduceLine_time (M := M)
  obtain ⟨c,run⟩ := M.mapList step
  have env : PolyIn (fun z : Unit × Tagged => u (answered z.2)) csize :=
    PolyIn.comp (f := Prod.snd) pu SizePoly.snd
  have small : SizePoly fun qs : List Tagged => ((),qs) :=
    (SizePoly.const ()).pair SizePoly.ident
  have total := PolyIn.comp (f := fun qs : List Tagged => ((),qs))
    (polyIn_sum_env env) small
  refine ⟨_,run,((PolyIn.const c).mul total).mono fun qs => ?_⟩
  simp only [List.map_map,List.length_map,Function.comp_def] <;> exact le_rfl

variable {A : Type} [Code A]

def finish (data : A → Arithmetic.Data) (z : A × Transcript) :=
  reconstruct (data z.1,z.2.map reduceLine)

/-- No assumption about the time to compute the answers. Only generation
of the arithmetic data and the size of the question list enter here. -/
theorem finish_time {data : A → Arithmetic.Data} {qs : A → List Tagged}
    (prep : PTS M data) (small : SizePoly qs) :
    ∃ t, M.Runs (finish data) t ∧ PolyIn (fun x => t (x,(qs x).map answered)) csize := by
  obtain ⟨a,first⟩ := M.fst (α := A) (β := Transcript)
  obtain ⟨b,second⟩ := M.snd (α := A) (β := Transcript)
  obtain ⟨u,make,pu⟩ := prep.1
  obtain ⟨v,reduce,pv⟩ := reduce_time (M := M)
  obtain ⟨w,read,pw⟩ := (reconstruct_time (M := M)).1
  let args := fun x => (data x,((qs x).map answered).map reduceLine)
  have argsSize : SizePoly args := by
    have short := small.comp report_list_size
    refine (prep.2.pair short).of_le fun x => ?_
    unfold args
    rw [reduce_map] <;> exact le_rfl
  have alg := M.comp (M.pair (M.comp first make) (M.comp second reduce)) read
  exact ⟨_,alg,(((PolyIn.const a).add pu).add
      ((PolyIn.const b).add (PolyIn.comp (f := qs) pv small))).add
    (PolyIn.comp (f := args) pw argsSize)⟩

end HasseJump.AnchorOrder.Batch
