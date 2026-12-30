import HasseDispatchAlignment

/-! Identify both endpoints of every interior edge, the physical
stack addresses in order, and the word in the continuous transcript.
A complete caller and a trace for its remaining work are required. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
open Routines Transfer Probes Replay Replay.Actions
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {K L : Type} [DecidableEq K] {P : Program K L} {initial : Option L} {s t : Store K}

/-- Two successful zero reads and two zero writes, in program order. -/
def accesses (ρ : Rename Alu K) (p : ℕ) : List (K × Fin 5) :=
  if p%2 = 0 then
    [(ρ.map .operand,1),(ρ.map .acc,1),(ρ.map .saved,3),(ρ.map .result,3)]
  else
    [(ρ.map .saved,1),(ρ.map .result,1),(ρ.map .operand,3),(ρ.map .acc,3)]

private theorem mounted_actions (ρ : Rename Alu K) (g : (DivPhase ⊕ Unit) → L) (rest : Store K)
    (code : Code Alu (DivPhase ⊕ Unit)) (v : Store Alu) :
    actions (code.mount ρ.map g) (ρ.embed rest v) =
      (actions code v).map (fun a => (ρ.map a.1,a.2)) := by
  induction code generalizing v with
  | jump | halt => rfl
  | put k b q ih =>
    simp only [Code.mount,actions,Rename.embed_map,List.map_cons]
    rw [ρ.embed_update,ih]
  | take k f ih =>
    simp only [Code.mount,actions,Rename.embed_map,List.map_cons]
    rw [ρ.embed_update,ih]

private theorem motion {p : ℕ} {v u : Transfer.File} (pass : p < 4) (move : Step p v u)
    (ρ : Rename Alu K) :
    (actions (divPass (.run false false (scanPC p))) (registers v)).map
      (fun a => (ρ.map a.1,a.2)) = accesses ρ p := by
  cases move <;> interval_cases p <;> first | omega | rfl

namespace Caller
variable (c : Caller P pad initial s)

def point (p j : ℕ) := cfg (some (c.labelAt p)) (c.fileAt p j)

theorem read_write {p j : ℕ} (valid : p < 196) (lt : j < hi p-lo p) :
    Turing.TM2.step (fun x => compile (P x)) (c.point p j) = some (c.point p (j+1)) ∧
    actions (P (c.labelAt p)) (c.fileAt p j) = accesses c.wire (phase p) := by
  obtain ⟨_,pass,positive,room,_⟩ := Probes.address p valid
  have move := Transfer.column width (Probes.index p) (phase p) (Probes.column p+j)
    (by omega) (by unfold width; omega)
  rw [Nat.add_assoc (Probes.column p)] at move
  have one := columns pass (Run.next (.nil _) move)
  have path := trace_mount_aux c.site (c.rest (p/4)) one rfl
  refine ⟨path.steps,?_⟩
  rw [labelAt,c.site,fileAt,mounted_actions]
  exact motion pass move c.wire

theorem edge {es : List (Edge K L)} (links : Linked P (cfg initial s) es (cfg none t))
    {p j : ℕ} (valid : p < 196) (lt : j < hi p-lo p) :
    es[lo p+j]? = some (c.point p j,c.point p (j+1)) ∧
    (es.map (edgeStamp P))[lo p+j]? = some 793 := by
  obtain ⟨step,ops⟩ := c.read_write valid lt
  obtain ⟨b,hit,actual⟩ := links.at_trace (c.at_offset valid lt.le) (by simp)
  have eq : b = c.point p (j+1) := Option.some.inj (actual.symm.trans step)
  rw [eq] at hit
  refine ⟨hit,?_⟩
  rw [List.getElem?_map,hit]
  change some (stamp (P (c.labelAt p)) (c.fileAt p j)) = some 793
  rw [stamp,ops,accesses]
  split <;> rfl

theorem continuous {v : Cells K} (caller : Caller P pad initial (store v))
    (tail : Trace P (some (caller.next ())) (caller.wire.embed (caller.rest 48) (output pad))
      none t remaining) :
    let es := transcript P initial v ⟨haltClock,t,(caller.halt tail).1⟩
    Linked P (cfg initial (store v)) es (cfg none t) ∧ es.length = haltClock ∧
    ∀ p < 196, ∀ j < hi p-lo p,
      es[lo p+j]? = some (caller.point p j,caller.point p (j+1)) ∧
      (es.map (edgeStamp P))[lo p+j]? = some 793 := by
  obtain ⟨links,len⟩ := transcript_spec (caller.halt tail).1
  exact ⟨links,len,fun _ h _ lt => caller.edge links h lt⟩

end Caller
end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
