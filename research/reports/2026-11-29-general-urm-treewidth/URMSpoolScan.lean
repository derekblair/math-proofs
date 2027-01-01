import URMSpoolCodes

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open Linker.Template Linker.Producer TableTape
variable {b : ℕ} {α : Type} {p : Codec α} {xs ys : List (State b)}

/-- The source in the result uses the bits returned by the second
pass. No auxiliary stack of waiting rows or callbacks is needed. -/
def sweep (s : Source xs) (good : ∀ u ∈ xs, Good u) (step : State b → Bank → Bank)
    (z : Bank) : Bank × Source xs :=
  let d := Child.scan (grouped step) z s.val.val (source_valid s good)
  (d.value.value.1,keepSource d.value.value.2 (restored s good (grouped step) z))

theorem sweep_eq (s : Source xs) (good : ∀ u ∈ xs, Good u) (step : State b → Bank → Bank)
    (z : Bank) :
    sweep s good step z = (xs.foldr (grouped step) z,s) := by
  apply Prod.ext
  · have h := Child.scan_eq (grouped step) z xs [] s.val.val (source_valid s good)
      (source_eq s) good
    simp only [sweep,h]
  · exact Subtype.ext ((sweep s good step z).2.property.trans s.property.symm)

def single (s : Source xs) (good : ∀ u ∈ xs, Good u) (step : State b → Bank → Bank)
    (z : Bank) := (sweep s good step z).1

theorem single_spec (s : Source xs) (good : ∀ u ∈ xs, Good u)
    (spec : State b → BranchGroup b (List α)) (step : State b → Bank → Bank)
    (ok : ∀ u, Handles p (spec u) (step u)) :
    Handles (series p) (across xs spec) (single s good step) := by
  have eq : single s good step = fun z => xs.foldr (grouped step) z := by
    funext z
    rw [single,sweep_eq]
  rw [eq]
  exact folded xs spec step ok

def crossStep (gy : ∀ v ∈ ys, Good v) (step : State b → State b → Bank → Bank)
    (u : State b) (r : Bank × Source ys) : Bank × Source ys :=
  let a := sweep r.2 gy (step u) (enter r.1)
  (leave a.1,a.2)

theorem cross_fold (rows : List (State b)) (r : Source ys) (gy : ∀ v ∈ ys, Good v)
    (step : State b → State b → Bank → Bank) (z : Bank) :
    rows.foldr (crossStep gy step) (z,r) =
      (rows.foldr (grouped fun u => single r gy (step u)) z,r) := by
  induction rows with
  | nil => rfl
  | cons u rows ih =>
    rw [List.foldr_cons,ih,List.foldr_cons]
    simp only [crossStep,grouped,single,sweep_eq]

def cross (l : Source xs) (r : Source ys) (gx : ∀ u ∈ xs, Good u) (gy : ∀ v ∈ ys, Good v)
    (step : State b → State b → Bank → Bank) (z : Bank) :=
  let d := Child.scan (crossStep gy step) (z,r) l.val.val (source_valid l gx)
  d.value.value.1.1

theorem cross_spec (l : Source xs) (r : Source ys)
    (gx : ∀ u ∈ xs, Good u) (gy : ∀ v ∈ ys, Good v)
    (spec : State b → State b → BranchGroup b (List α))
    (step : State b → State b → Bank → Bank)
    (ok : ∀ u v, Handles p (spec u v) (step u v)) :
    Handles (series (series p)) (across xs fun u => across ys (spec u))
      (cross l r gx gy step) := by
  have eq : cross l r gx gy step =
      fun z => xs.foldr (grouped fun u => single r gy (step u)) z := by
    funext z
    have h := Child.scan_eq (crossStep gy step) (z,r) xs [] l.val.val (source_valid l gx)
      (source_eq l) gx
    simp only [cross,h,cross_fold]
  rw [eq]
  exact folded xs (fun u => across ys (spec u)) (fun u => single r gy (step u))
    (fun u => single_spec r gy (spec u) (step u) (ok u))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.sweep_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.single_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.cross_fold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.cross_spec
