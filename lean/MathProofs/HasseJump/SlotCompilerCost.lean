import MathProofs.HasseJump.SlotStackSize
import MathProofs.HasseJump.SlotBankCost
import MathProofs.HasseTreedepth.TreeMachine

/-! # Charging a numerical compiler to its local instruction generator

The prefix estimate is unconditional. The time premise is on a single
job, which contains neither a tape nor the plan accumulated so far.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open HasseTreedepth Param
open Frontier.Transfer.Traversal (pts_tail)
open Extrema.Program (Packet budget scale poly_budget)
noncomputable section

def allowance (k : ℕ) := (2*k+1)^(2*k) * 2^(2*k) + (4*k+1)^(4*k)
abbrev Task := ℕ × ℕ × List Node
abbrev Tick := (ℕ × ℕ) × State × Node

def workspace (q : Task) := room q.2.1 q.1 q.2.2.length
def tickCost (q : Tick) := csize q + allowance q.1.1

private theorem parameters (q : Task) :
    q.1 + q.2.1 + q.2.2.length ≤ csize q := by
  have l := length_le_csize q.2.2
  change _ ≤ q.1+1 + (q.2.1+1 + csize q.2.2 + 1) + 1
  omega

private theorem poly_dimensions :
    PolyIn (fun q : Task => scale q.2.1 q.1 q.2.2.length) (charge allowance) := by
  refine PolyIn.self.mono fun q => ?_
  have h := parameters q
  unfold charge scale allowance
  omega

theorem poly_workspace : PolyIn workspace (charge allowance) := by
  have pk := PolyIn.comp (f := fun q : Task => (q.2.1,q.1,q.2.2.length))
    poly_budget poly_dimensions
  have small : PolyIn (fun q : Task => csize q) (charge allowance) :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have k : PolyIn (fun q : Task => q.1) (charge allowance) :=
    small.mono fun q => by have := parameters q; omega
  have n : PolyIn (fun q : Task => q.2.1) (charge allowance) :=
    small.mono fun q => by have := parameters q; omega
  have len : PolyIn (fun q : Task => q.2.2.length) (charge allowance) :=
    small.mono fun q => by have := parameters q; omega
  have v : PolyIn (fun q : Task => (2*q.1+1)^(2*q.1) * 2^(2*q.1)) (charge allowance) :=
    poly_dimensions.mono fun q => by unfold scale; omega
  have lines := ((PolyIn.const 2).mul len).mul (v.mul (n.add (PolyIn.const 1)))
  have support := ((k.mul k).add k).add (PolyIn.const 1)
  have item := (lines.add support).add (PolyIn.const 2)
  exact pk.add (((len.mul item).add len).add (PolyIn.const 1))

def process (q : Task) := run rules q.1 q.2.1 q.2.2

theorem process_size : PolyIn (fun q => csize (process q)) (charge allowance) :=
  (PolyIn.comp (f := fun q : Task => (q.2.1,q.1,q.2.2.length)) poly_budget
    poly_dimensions).mono fun q => run_size _ _ _

variable {M : CostModel}

theorem pts_input : PTS M fun q : ℕ × Tape => (q.1,annotate q.2) :=
  PTS.fst.pair (PTS.snd.comp pts_annotate)

theorem emitter_size : PolyIn (fun q => csize (emitter q)) (charge allowance) := by
  have p := pts_input (M := HasseTreedepth.Param.treeModel)
  have small : PolyIn (fun q : ℕ × Tape => csize q) (charge allowance) :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have palette : PolyIn (fun q : ℕ × Tape => allowance q.1) (charge allowance) :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  exact PolyIn.comp (f := fun q : ℕ × Tape => (q.1,annotate q.2)) process_size
    ((PolyIn.comp (f := id) p.2 small).add palette)

theorem pts_request : PTS M fun q : Tick => (q.1.1,request q.1.2 q.2.1 q.2.2) := by
  have a : PTS M fun q : Tick => q.2.2 := PTS.snd.snd'
  have s : PTS M fun q : Tick => q.2.1 := PTS.snd.fst'
  have ix := PTS.cond' (PTS.eq' a.snd'.fst' (PTS.const 2)) (PTS.const 1) (PTS.const 0)
  have l := PTS.getD' s.snd'.fst' ix emptyFrame
  have r := PTS.getD' s.snd'.fst' (PTS.const 0) emptyFrame
  exact PTS.fst.fst'.pair (PTS.fst.snd'.pair ((PTS.length' s.fst').pair (a.pair (l.pair r))))

theorem pts_commit : PTS M fun q : (State × Node) × Piece => commit q.1.1 q.1.2 q.2 := by
  have s : PTS M fun q : (State × Node) × Piece => q.1.1 := PTS.fst.fst'
  have a : PTS M fun q : (State × Node) × Piece => q.1.2.2.1 := PTS.fst.snd'.snd'.fst'
  have tail := pts_tail s.snd'.fst' emptyFrame
  have rest := PTS.cond' (PTS.lt' a (PTS.const 2)) s.snd'.fst'
    (PTS.cond' (PTS.eq' a (PTS.const 2)) (pts_tail tail emptyFrame) tail)
  exact (PTS.append' s.fst' PTS.snd.snd'.fst').pair
    ((PTS.cons' ((PTS.length' s.fst').pair PTS.snd.fst') rest).pair PTS.snd.snd'.snd')

theorem step_time (p : Within M (charge allowance) rules) :
    Within M tickCost (fun q : Tick => step rules q.1.1 q.1.2 q.2.1 q.2.2) := by
  have ctl : Within M tickCost (fun q : Tick => q.2) :=
    Within.of_pts PTS.snd (fun _ => Nat.le_add_right _ _)
  have call := Within.pre (r := fun q : ℕ × Job => allowance q.1)
    pts_request p (fun q => allowance q.1.1) (fun _ => rfl)
  exact (ctl.pair call).post pts_commit

end
end HasseJump.Clique.Slots.Syntax.Compiler
