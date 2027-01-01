import HassePairedViews
import HasseRecorderIndex

/-! Keep just the next tile's affine inputs. Even at a checkpoint
chosen by a different grouping, its queries use absolute log positions. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {keep : ℕ → Bool}

def previewView (p : Recorder I keep) (depth : ℕ) : PairedView :=
  match p.state.pc with
  | none => ⟨[],0⟩
  | some l => nextView pairedCode pairedMatch depth l p.state.stacks

theorem previewView_tile (p : Recorder I keep) (depth : ℕ) :
    (p.previewView depth).tile = p.preview depth := by
  cases h : p.state.pc with
  | none => rewrite [previewView,preview,h]; rfl
  | some l =>
    rw [previewView,preview,h]
    exact (nextView_ok pairedCode pairedMatch depth l p.state.stacks).1

theorem previewView_at (p : Recorder I keep) (depth j : ℕ)
    (hit : j < (p.preview depth).ticks) :
    ((p.previewView depth).lookup pairedCode j).map Shot.edge =
      (pairedLog I)[p.state.acc.steps+j]? := by
  rw [TileView.lookup_eq,← List.getElem?_drop]
  have lt : j < ((p.previewView depth).edges pairedCode).length := by
    rw [TileView.length,p.previewView_tile]
    exact hit
  cases pc : p.state.pc with
  | none => rw [preview,pc] at hit; exact (Nat.not_lt_zero j hit).elim
  | some l =>
    have rest := p.valid.path.remaining
    rw [pc] at rest
    have path := (advance_ok pairedCode pairedMatch depth l p.state.stacks).1
    obtain ⟨tail,_,more⟩ := path.cut rest
    have edges := (nextView_ok pairedCode pairedMatch depth l p.state.stacks).2.2
    have split := (rest.unique (edges.append more) rfl rfl).1
    rw [previewView,pc] at lt ⊢
    rw [split,List.getElem?_append_left lt]

theorem previewView_global (p : Recorder I keep) (depth other j : ℕ)
    (hit : j < (p.preview depth).ticks) :
    ((p.previewView depth).lookup pairedCode j).map Shot.edge =
      (findShot pairedCode (pairedViews I other) (p.state.acc.steps+j)).map Shot.edge := by
  rw [p.previewView_at depth j hit,view_at]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
