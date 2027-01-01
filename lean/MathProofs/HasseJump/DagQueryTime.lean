import MathProofs.HasseJump.DagQueries
import MathProofs.HasseJump.DagTime
import MathProofs.HasseJump.OrientQueryTime

/-! # End-to-end bounds in the original DAG palette -/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param
open Compiler (allowance byPalette fpt_of_charge indexing_time evaluate_time)
open Dag (width)
open Binary (Word)
variable {M : CostModel}

private theorem finish {A B C : Type} [Code A] [Code B] [Code C]
    {f : A → B} {g : B → C} {u : A → ℕ} {v : B → ℕ}
    (before : Within M (fun a => csize a + u a) f)
    (after : Within M (fun b => csize b + v b) g)
    (eq : ∀ a, v (f a) = u a) :
    Within M (fun a => csize a + u a) (fun a => g (f a)) := by
  have extra : PolyIn (fun a => v (f a)) (fun a => csize a + u a) :=
    PolyIn.self.mono fun a => (eq a).le.trans (Nat.le_add_left _ _)
  exact before.comp after (before.2.add extra)

theorem report_time : Within M (fun q : Source => csize q + allowance (width q.1)) report := by
  have input : PTS M fun q : Source => q := PTS.ident
  have start := (prepare_time input 0).post Orientation.pts_erase
  have run := finish (v := fun q : ℕ × Tape => allowance q.1) start evaluate_time (fun _ => rfl)
  exact run

theorem conditioned_time :
    Within M (fun q : Input => csize q + allowance (width q.1.1+2)) conditioned := by
  have input : PTS M fun q : Input => q.1 := PTS.fst
  have arg : Within M (fun q : Input => csize q + allowance (width q.1.1+2))
      (fun q => q.2) := Within.of_pts PTS.snd (fun _ => Nat.le_add_right _ _)
  have run := finish (v := fun q : Input => allowance (q.1.1+2))
    ((prepare_time input 2).pair arg) (indexing_time (M := M)).1 (fun _ => rfl)
  exact run

theorem index_time :
    Within M (fun q : Query => csize q + allowance (width q.1.1+2)) indexWalk := by
  have input : PTS M fun q : Query => q.1 := PTS.fst
  have arg : Within M (fun q : Query => csize q + allowance (width q.1.1+2))
      (fun q => q.2) := Within.of_pts PTS.snd (fun _ => Nat.le_add_right _ _)
  have run := finish (v := fun q : Query => allowance (q.1.1+2))
    ((prepare_time input 2).pair arg) (indexing_time (M := M)).2.1 (fun _ => rfl)
  exact run

theorem vertices_time :
    Within M (fun q : Input => csize q + allowance (width q.1.1+2)) vertices := by
  let s := fun q : Input => csize q + allowance (width q.1.1+2)
  have input : PTS M fun q : Input => q.1 := PTS.fst
  have arg : Within M s (fun q => q.2) :=
    Within.of_pts PTS.snd (fun _ => Nat.le_add_right _ _)
  have data : Within M s (fun q => matrix q.1) :=
    Within.of_pts (input.comp pts_matrix) (fun _ => Nat.le_add_right _ _)
  have run := finish (v := fun q : PosetCode × Source × Word => allowance (q.2.1.1+2))
    (data.pair ((prepare_time input 2).pair arg)) (indexing_time (M := M)).2.2 (fun _ => rfl)
  exact run

theorem first_time :
    Within M (fun q : Source => csize q + allowance (width q.1+2)) firstList :=
  Within.pre (r := fun q : Input => allowance (width q.1.1+2))
    (PTS.ident.pair (PTS.const ([] : Word))) vertices_time
    (fun q => allowance (width q.1+2)) (fun _ => rfl)

theorem dag_fpt (M : CostModel) :
    FPTComputable M (byPalette fun q : Source => q.1) report ∧
    FPTComputable M (byPalette fun q : Input => q.1.1) conditioned ∧
    FPTComputable M (byPalette fun q : Query => q.1.1) indexWalk ∧
    FPTComputable M (byPalette fun q : Input => q.1.1) vertices ∧
    FPTComputable M (byPalette fun q : Source => q.1) firstList := by
  let extra := fun k => allowance (width k+2)
  exact ⟨fpt_of_charge (fun q : Source => q.1) (fun k => allowance (width k)) report_time,
    fpt_of_charge (fun q : Input => q.1.1) extra conditioned_time,
    fpt_of_charge (fun q : Query => q.1.1) extra index_time,
    fpt_of_charge (fun q : Input => q.1.1) extra vertices_time,
    fpt_of_charge (fun q : Source => q.1) extra first_time⟩

end HasseJump.Clique.Slots.Syntax.Shortcut
