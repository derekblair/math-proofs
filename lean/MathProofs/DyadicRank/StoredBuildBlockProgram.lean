import MathProofs.DyadicRank.StoredBuildBlockRun

/-! A whole tree returns at scratch zero. One register per emitted
gate suffices, including on a tree with only the zero instruction. -/
namespace DyadicRank.StoredBuild.Block
open Tape.Formula (initial slot)
open Tape.Ram (SimpleCode)
open StoredJet (Site Program)
variable {n p : ℕ} {R : Type} [CommRing R]

def program (a : Block (Site n p)) : Program n p :=
  ⟨a.cost-1,emitTo (a.cost-1) a 0 []⟩

theorem program_eq (a : Block (Site n p)) (v : Site n p → R) :
    StoredSynth.result a.program v = eval v a := by
  have hp := a.positive
  have hs : 0+a.cost ≤ a.cost-1+1 := by omega
  obtain ⟨y,hy,_,_,he⟩ :=
    emit_run v a 0 hs (initial (a.cost-1) v) (fun _ => rfl)
  change Tape.run (emitTo (a.cost-1) a 0 []) (initial (a.cost-1) v)
    (slot (Site n p) (a.cost-1) 0) = _
  rw [hy]
  exact he

theorem program_spec (a : Block (Site n p)) (ha : a.Simple) :
    SimpleCode a.program.code ∧ a.program.code.length ≤ a.cost ∧ a.program.k+1 ≤ a.cost := by
  have hp := a.positive
  obtain ⟨hs,he⟩ := emit_spec (k := a.cost-1) a ha 0 [] (by simp [SimpleCode])
  exact ⟨hs,he.le,show a.cost-1+1 ≤ a.cost by omega⟩

end DyadicRank.StoredBuild.Block
