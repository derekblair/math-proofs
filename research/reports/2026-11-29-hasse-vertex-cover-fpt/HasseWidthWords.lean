import HasseProductWords
import HasseTandemWidth

/-! Lift the local action list through both compiler embeddings to
the absolute positions in the original controller. The width program
reads only the unary size and scale, even with a nonempty parked mask. -/
namespace HasseCounting.Stack.SampleSweep
open Packed Replay.Actions HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def widthWords (m n : ℕ) :=
  let x := m*(n+1)
  (((((((((((((copyWords n ++ [9]) ++ productWords m (n+1)) ++ copyWords x) ++
    productWords x x) ++ productWords (x*x) x) ++ twiceWords (x*x*x)) ++
    twiceWords (2*(x*x*x))) ++ twiceWords (2*(2*(x*x*x)))) ++ runWords (x*x) 7) ++
    runWords x 7) ++ runWords x 7) ++ runWords (n+1) 7) ++ runWords m 7)

theorem width_words (m n : ℕ) (s : Store Reg) :
    (widthRoute m n s).Spells (widthWords m n) := by
  dsimp only [widthRoute,widthWords]
  refine Route.Spells.join (Route.Spells.join (Route.Spells.join (Route.Spells.join
    (Route.Spells.join (Route.Spells.join (Route.Spells.join (Route.Spells.join
    (Route.Spells.join (Route.Spells.join (Route.Spells.join (Route.Spells.join
    (Route.Spells.join ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact copy_words (by decide) _ _ _
  · exact push_words _ _ _
  · exact product_words (by decide) _ _ _ _
  · exact copy_words (by decide) _ _ _
  · exact product_words (by decide) _ _ _ _
  · exact product_words (by decide) _ _ _ _
  · exact twice_words (by decide) _ _
  · exact twice_words (by decide) _ _
  · exact twice_words (by decide) _ _
  all_goals exact drop_words _ _ _

namespace Segment
variable {L : Type} {P : Program Bus L}

private theorem invoke_stamp (p : Flow Reg) (a : p.Lbl)
    (site : Site P (invoke p a wire)) (rest : Store Bus) (s : Store Reg) (x : p.Lbl) :
    stamp (P (site.addr (.inl x))) (wire.embed rest s) = stamp (asRoutine p x) s := by
  let r := (asRoutine p).onto wire.map
  have outer : Mounted P (Rename.id Bus) r (fun i => site.addr (.inl i))
      (fun _ => site.next) := fun i => site.placed (.inl i)
  let g := Sum.elim (fun i => site.addr (.inl i)) (fun _ : Unit => site.next)
  have step : P (site.addr (.inl x)) = (r x).mount (fun k => k) g := outer x
  rw [step,jump_stamp]
  exact mount_stamp wire id rest (asRoutine p x) s

/-- The independently decoded instruction at each offset gives
the word there, for every input size and all caller stacks. -/
theorem width_stamp (site : Site P pairedInterpolation) (m n : ℕ) (s : Store Reg)
    (rest : Store Bus) (j : ℕ) (lt : j < finishCost m n) :
    let x := (widthRoute m n s).point j
    (widthWords m n)[j]? = some (stamp (P (widthLabel site x.1))
      (wire.embed rest (unpack x.2))) := by
  let p := Flow.seq clean (.seq prepare pairedSweep)
  let x := (widthRoute m n s).point j
  let addr : finishWidth.Lbl → p.Lbl ⊕ Unit := fun i => .inl (.inr (.inl (.inr i)))
  let next : p.Lbl ⊕ Unit := pairedSweep.entry (fun i => .inl (.inr (.inr i))) (.inr ())
  have localWord := (width_words m n s).2 addr next j lt
  have step := invoke_stamp p (.inl (.inl (.inl ()))) site.right.left rest
    (unpack x.2) (.inr (.inl (.inr x.1)))
  exact localWord.trans (congrArg some step.symm)

namespace Witness.Tandem

theorem predict_list (I : Input) (j : ℕ) (lt : j < finishCost 66283 I.n) :
    (widthWords 66283 I.n)[j]? = some (predictWidth I (widthBoundary I.n+j)) := by
  dsimp only [predictWidth]
  rw [Nat.add_sub_cancel_left,action_word,pack_width]
  exact width_stamp pairedSite 66283 I.n (widthRest I)
    (Replay.store (callCells I ⟨0,0,0⟩)) j lt

end Witness.Tandem
end Segment
end HasseCounting.Stack.SampleSweep
