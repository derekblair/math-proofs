import MathProofs.HasseJump.FlatQueries

/-! # Charges for all inputs including the polynomial translation

Correctness requires a presentation and height at most two. The time
bounds apply to raw data, including malformed tapes.
-/

namespace HasseJump.Clique.Flat
open HasseTreedepth Param Slots.Syntax
open Slots.Syntax.Orientation (Data RequestCode pts_erase)
open Slots.Syntax.Compiler (allowance byPalette fpt_of_charge indexing_time evaluate_time)
open Binary (Word)

variable {M : CostModel}

theorem report_time :
    Within M (fun q : Data => csize q + allowance q.2.1) report :=
  Within.pre (r := fun q : ℕ × Tape => allowance q.1)
    (pts_translate.comp pts_erase) evaluate_time (fun q => allowance q.2.1) (fun _ => rfl)

theorem conditioned_time :
    Within M (fun q : Data × Word => csize q + allowance (q.1.2.1+2)) conditioned := by
  have pre : PTS M fun q : Data × Word => (translate q.1,q.2) :=
    (PTS.fst.comp pts_translate).pair PTS.snd
  exact Within.pre (r := fun q : Input => allowance (q.1.1+2)) pre
    (indexing_time (M := M)).1 (fun q => allowance (q.1.2.1+2)) (fun _ => rfl)

theorem index_time :
    Within M (fun q : RequestCode => csize q + allowance (q.1.2.1+2)) indexWalk := by
  have pre : PTS M fun q : RequestCode => (translate q.1,q.2) :=
    (PTS.fst.comp pts_translate).pair PTS.snd
  exact Within.pre (r := fun q : Query => allowance (q.1.1+2)) pre
    (indexing_time (M := M)).2.1 (fun q => allowance (q.1.2.1+2)) (fun _ => rfl)

theorem vertices_time :
    Within M (fun q : Data × Word => csize q + allowance (q.1.2.1+2)) vertices := by
  have pre : PTS M fun q : Data × Word => (q.1.1,translate q.1,q.2) :=
    PTS.fst.fst'.pair ((PTS.fst.comp pts_translate).pair PTS.snd)
  exact Within.pre (r := fun q : PosetCode × Source × Word => allowance (q.2.1.1+2)) pre
    (indexing_time (M := M)).2.2 (fun q => allowance (q.1.2.1+2)) (fun _ => rfl)

theorem first_time :
    Within M (fun q : Data => csize q + allowance (q.2.1+2)) firstList :=
  Within.pre (r := fun q : Data × Word => allowance (q.1.2.1+2))
    (PTS.ident.pair (PTS.const ([] : Word))) vertices_time
    (fun q => allowance (q.2.1+2)) (fun _ => rfl)

theorem fpt (M : CostModel) :
    FPTComputable M (byPalette fun q : Data => q.2.1) report ∧
    FPTComputable M (byPalette fun q : Data × Word => q.1.2.1) conditioned ∧
    FPTComputable M (byPalette fun q : RequestCode => q.1.2.1) indexWalk ∧
    FPTComputable M (byPalette fun q : Data × Word => q.1.2.1) vertices ∧
    FPTComputable M (byPalette fun q : Data => q.2.1) firstList := by
  let extra := fun k => allowance (k+2)
  exact ⟨fpt_of_charge (fun q : Data => q.2.1) allowance report_time,
    fpt_of_charge (fun q : Data × Word => q.1.2.1) extra conditioned_time,
    fpt_of_charge (fun q : RequestCode => q.1.2.1) extra index_time,
    fpt_of_charge (fun q : Data × Word => q.1.2.1) extra vertices_time,
    fpt_of_charge (fun q : Data => q.2.1) extra first_time⟩

end HasseJump.Clique.Flat
