import HasseMountedWords
import HasseUnitPacketRun

/-! Only the dispatch configuration and the equations for the placed
routine are needed here. The rest of the controller's stacks can have
arbitrary contents. This argument does not assert that the fast packet
reader accepts the original five guides. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
open HasseVertexCoverFPT (Input)
open Replay.Batch Routines
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def operands : Store Alu :=
  let y := bits width 1
  Routines.alu [] y (bits width 0) y.reverse [] [] []

def quotient : Store Alu :=
  let y := bits width 1
  Routines.alu [] y (bits width 0) [] [] [] y

theorem placed {ι : DivPhase → Label pairedBody.Lbl} {ε : Unit → Label pairedBody.Lbl}
    {ρ : Rename Alu Bus} (site : Mounted pairedCode ρ divPass ι ε)
    (rest : Store Bus) (sx sy : Bool) :
    Follows pairedCode (some (ι (.run sx sy .start))) (ρ.embed rest operands)
      (some (ι (.dropR sx sy))) (ρ.embed rest quotient) (localWords width) := by
  have path := UnitPackets.routine pad (by decide) sx sy
  dsimp only at path
  rw [UnitPackets.exact_words pad (by decide)] at path
  exact Follows.mount site rest path

/-- The hypothesis fixes only the seven registers at the entry.
No claim about the clocks following that entry is an input. -/
def Prepared (I : Input) (k : ℕ) : Prop :=
  ∃ (s : Active) (ρ : Rename Alu Bus) (ι : DivPhase → Label pairedBody.Lbl)
    (ε : Unit → Label pairedBody.Lbl) (sx sy : Bool),
    Aligned I s ∧ s.acc.steps = entry k ∧ Mounted pairedCode ρ divPass ι ε ∧
    s.pc = some (ι (.run sx sy .start)) ∧
    ∀ r, memory s.stacks 0 (ρ.map r) = operands r

theorem Prepared.words {I : Input} {k : ℕ} (h : Prepared I k) :
    ∃ tail, (allCodes I).drop (entry k) = localWords width ++ tail := by
  obtain ⟨s,ρ,ι,ε,sx,sy,valid,clock,site,pc,regs⟩ := h
  have path := placed site (memory s.stacks 0) sx sy
  have store : ρ.embed (memory s.stacks 0) operands = memory s.stacks 0 := by
    have eq : operands = fun r => memory s.stacks 0 (ρ.map r) := funext fun r => (regs r).symm
    rw [eq,ρ.embed_self]
  rw [← pc,store] at path
  obtain ⟨tail,split,_⟩ := path.cut valid.remaining
  refine ⟨codes tail,?_⟩
  rw [← clock,allCodes,codes,← List.map_drop]
  exact split

theorem Prepared.probe {I : Input} {p : ℕ} (h : Prepared I (p/4)) (bound : p < 196)
    (a b : ℕ) : Tandem.checkInterval I a b (fun _ => 793) (Probes.lo p,Probes.hi p) = true := by
  obtain ⟨tail,words⟩ := h.words
  have early : Probes.start p ≤ Probes.lo p := by
    rw [(Probes.address p bound).2.2.2.2.2.2]
    exact Nat.le_add_right _ _
  rw [Tandem.check_interval]
  intro i low high
  have hit := Probes.prediction p (i-Probes.lo p) bound (by omega)
  rw [Nat.add_sub_of_le low] at hit
  have fits := (List.getElem?_eq_some_iff.mp hit).1
  change (allCodes I).drop (Probes.start p) = _ at words
  have code := congrArg (fun xs : List ℕ => xs[i-Probes.start p]?) words
  dsimp only at code
  rw [List.getElem?_drop,Nat.add_sub_of_le (early.trans low),List.getElem?_append_left fits] at code
  exact code.trans hit

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
