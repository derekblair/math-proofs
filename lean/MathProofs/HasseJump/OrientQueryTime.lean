import MathProofs.HasseJump.OrientQueries
import MathProofs.HasseJump.OrientTime

/-! # Four undirected expression bounds and automatic optimal search -/
namespace HasseJump.Clique.Slots.Syntax.Orientation
open HasseTreedepth Param
open Compiler (allowance byPalette fpt_of_charge indexing_time evaluate_time)
open Binary (Word)
variable {M : CostModel}

theorem pts_erase : PTS M erase := by
  have k : PTS M fun q : Source => q.1 := PTS.fst
  exact k.pair (pts_expand k (PTS.const []) (PTS.const 0) (PTS.const 0) PTS.snd.snd')

theorem report_time :
    Within M (fun q : Data => csize q + allowance (4*q.2.1)) report :=
  Within.pre (r := fun q : ℕ × Tape => allowance q.1)
    (pts_translate.comp pts_erase) evaluate_time (fun q => allowance (4*q.2.1)) (fun _ => rfl)

theorem conditioned_time :
    Within M (fun q : Data × Word => csize q + allowance (4*q.1.2.1+2)) conditioned := by
  have pre : PTS M fun q : Data × Word => (translate q.1,q.2) :=
    (PTS.fst.comp pts_translate).pair PTS.snd
  exact Within.pre (r := fun q : Input => allowance (q.1.1+2)) pre
    (indexing_time (M := M)).1 (fun q => allowance (4*q.1.2.1+2)) (fun _ => rfl)

theorem index_time :
    Within M (fun q : RequestCode => csize q + allowance (4*q.1.2.1+2)) indexWalk := by
  have pre : PTS M fun q : RequestCode => (translate q.1,q.2) :=
    (PTS.fst.comp pts_translate).pair PTS.snd
  exact Within.pre (r := fun q : Query => allowance (q.1.1+2)) pre
    (indexing_time (M := M)).2.1 (fun q => allowance (4*q.1.2.1+2)) (fun _ => rfl)

theorem vertices_time :
    Within M (fun q : Data × Word => csize q + allowance (4*q.1.2.1+2)) vertices := by
  have pre : PTS M fun q : Data × Word => (q.1.1,translate q.1,q.2) :=
    PTS.fst.fst'.pair ((PTS.fst.comp pts_translate).pair PTS.snd)
  exact Within.pre (r := fun q : PosetCode × Source × Word => allowance (q.2.1.1+2)) pre
    (indexing_time (M := M)).2.2 (fun q => allowance (4*q.1.2.1+2)) (fun _ => rfl)

theorem first_time :
    Within M (fun q : Data => csize q + allowance (4*q.2.1+2)) firstList :=
  Within.pre (r := fun q : Data × Word => allowance (4*q.1.2.1+2))
    (PTS.ident.pair (PTS.const ([] : Word))) vertices_time
    (fun q => allowance (4*q.2.1+2)) (fun _ => rfl)

theorem undirected_fpt (M : CostModel) :
    FPTComputable M (byPalette fun q : Data => q.2.1) report ∧
    FPTComputable M (byPalette fun q : Data × Word => q.1.2.1) conditioned ∧
    FPTComputable M (byPalette fun q : RequestCode => q.1.2.1) indexWalk ∧
    FPTComputable M (byPalette fun q : Data × Word => q.1.2.1) vertices ∧
    FPTComputable M (byPalette fun q : Data => q.2.1) firstList := by
  let extra := fun k => allowance (4*k+2)
  exact ⟨fpt_of_charge (fun q : Data => q.2.1) (fun k => allowance (4*k)) report_time,
    fpt_of_charge (fun q : Data × Word => q.1.2.1) extra conditioned_time,
    fpt_of_charge (fun q : RequestCode => q.1.2.1) extra index_time,
    fpt_of_charge (fun q : Data × Word => q.1.2.1) extra vertices_time,
    fpt_of_charge (fun q : Data => q.2.1) extra first_time⟩

end HasseJump.Clique.Slots.Syntax.Orientation
