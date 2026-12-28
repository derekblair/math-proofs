import MathProofs.DyadicRank.StoredDagInvariant
import MathProofs.DyadicRank.StoredJetReference

/-! Exact length and correctness of the shared code over every
commutative ring, including square-zero extensions. -/
noncomputable section
namespace DyadicRank.StoredDag
open Finset Tape
open Tape.Formula (slot initial value)
open StoredJet (Program Site)
open scoped Classical
variable {I K : Type} [CommRing K] {n p : ℕ}

def compile (a : Formula I) : Code (Space (keys a)) :=
  let j := slot I (keys a).card 0
  emit (keys a) a ∅ ++ [(j,.const 1),(j,.mul j (source (keys a) a))]

theorem compile_length (a : Formula I) : (compile a).length = (keys a).card+2 := by
  have h := length (keys a) a ∅
  rw [card_empty,add_zero,empty_union] at h
  simp only [compile,List.length_append,h,List.length_cons,List.length_nil]

theorem compile_eq [DecidableEq I] (a : Formula I) (x : I → K) :
    run (compile a) (initial (keys a).card x) (slot I (keys a).card 0) = value x a := by
  have h : Valid (keys a) x ∅ (initial (keys a).card x) :=
    ⟨empty_subset _,fun _ => rfl,by simp⟩
  have hr := valid_emit a (fun _ he => he) h
  rw [empty_union] at hr
  have he := hr.read a (fun _ he => he)
  simp only [compile,run_append,run,Function.update_self,eval,Function.update_of_ne
    (source_ne a),he,Int.cast_one,one_mul]

def program (a : Formula (Site n p)) : Program n p := ⟨(keys a).card,compile a⟩

theorem program_eq (a : Formula (Site n p)) (x : Site n p → K) :
    run (program a).code (initial (program a).k x) (slot (Site n p) (program a).k 0) =
      value x a := compile_eq a x

end DyadicRank.StoredDag
