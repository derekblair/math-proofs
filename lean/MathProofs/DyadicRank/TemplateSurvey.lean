import MathProofs.DyadicRank.TemplateCode
import MathProofs.DyadicRank.WalkLayout

/-! Read the stored jobs and the fixed template to size the shared
instruction and frame array. No addresses need encoding at this stage. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Template
open Tape (Formula)
open Tape.Ram
open Arena (Word narrow)
open Route (Input)
variable {I : Type} {n p L : ℕ}

def pulse (u : Word L × ℕ) (_ : Op I) := tick u

theorem visit_pulse (f : Formula I) (s : ℕ) (u : Word L × ℕ) :
    visit pulse f s u = countOps f u := by
  induction f generalizing s u with
  | lit | leaf => rfl
  | node m a b ha hb => simp only [visit,ha,hb,pulse,countOps]

def survey (L : ℕ) (code : List (Block p)) : List (Parcel n) → Word L × ℕ
  | [] => (narrow L 0,1)
  | j::js =>
    let u := survey L code js
    let v := tick (stream pulse code j (narrow L 0,0))
    includePart u v

theorem survey_eq (L p : ℕ) (js : List (Job n)) :
    survey L (program p) (js.map turn) = measureParts L id (trees p js) := by
  unfold trees
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.map_cons,survey,measureParts,ih,program_eq,visit_pulse]
    rfl

def provisionJobs (b : ℕ) (code : List (Block p)) (js : List (Parcel n)) :=
  let u := survey (stackWidth n p) code js
  let v := newStore (PairFile n p) b u.1
  (v.1,u.2+v.2)

theorem provision_eq (b p : ℕ) (js : List (Job n)) :
    provisionJobs b (program p) (js.map turn) = allocate b (trees p js) := by
  rw [provisionJobs,survey_eq,allocate]

theorem provisionJobs_spec {N : Input n} {js : List (Job n)} (h : Covers N p js) (b : ℕ) :
    let z := provisionJobs b (program p) (js.map turn)
    z.1.size = programDepth N p ∧ z.2 = setupFee b N p := by
  rw [provision_eq]
  exact h.allocate_spec b

end DyadicRank.Sieve.Pinned.Discovery.Template
