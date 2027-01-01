import HasseGuideSetup
import HasseGuideTail
import HasseWidthMatch

/-! Keep both embeddings in the code equations. A subflow's exit
lies in the surrounding routine and can be outside finishWidth.
Every internal instruction has its own local label. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000



abbrev PC := Label pairedBody.Lbl
abbrev BuilderPC := (Flow.seq clean (.seq prepare pairedSweep)).Lbl ⊕ Unit

def internal (x : finishWidth.Lbl) : BuilderPC := .inl (.inr (.inl (.inr x)))

def mountPC : BuilderPC → PC :=
  Sum.elim (fun i => pairedSite.right.left.addr (.inl i)) (fun _ => pairedSite.right.left.next)

def linkCode (c : Code Reg BuilderPC) : Code Bus PC :=
  (c.mount wire.map id).mount id mountPC

structure Place (p : Flow Reg) where
  localPC : p.Lbl → finishWidth.Lbl
  unique : Function.Injective localPC
  next : BuilderPC
  code : ∀ i, pairedCode (widthLabel pairedSite (localPC i)) =
    linkCode (p.code (fun x => internal (localPC x)) next i)

def builder : Place finishWidth where
  localPC := id
  unique := fun _ _ h => h
  next := pairedSweep.entry (fun i => .inl (.inr (.inr i))) (.inr ())
  code x := pairedSite.right.left.placed (.inl (.inr (.inl (.inr x))))

namespace Place
variable {p q : Flow Reg} {c : Code Reg Bool}

def start (s : Place p) := mountPC (p.entry (fun i => internal (s.localPC i)) s.next)
def stop (s : Place p) := mountPC s.next
def label (s : Place p) (x : p.Lbl) := widthLabel pairedSite (s.localPC x)

theorem placed (s : Place p) (i : p.Lbl) :
    pairedCode (s.label i) = linkCode (p.code (fun x => internal (s.localPC x)) s.next i) :=
  s.code i

theorem same (s : Place p) (x : p.Lbl) :
    pairedMatch.same (s.label x) (s.label x) = true := (width_match _ _).mpr rfl

theorem distinct (s : Place p) {x y : p.Lbl} (ne : x ≠ y) :
    s.label x ≠ s.label y := by
  intro e
  have ok := s.same x
  rw [e] at ok
  have cmp : pairedMatch.same (s.label x) (s.label y) = true := by rw [e]; exact ok
  exact ne (s.unique ((width_match _ _).mp cmp))

def left (s : Place (.seq p q)) : Place p where
  localPC i := s.localPC (.inl i)
  unique := fun _ _ h => Sum.inl.inj (s.unique h)
  next := q.entry (fun i => internal (s.localPC (.inr i))) s.next
  code i := s.code (.inl i)

def right (s : Place (.seq p q)) : Place q where
  localPC i := s.localPC (.inr i)
  unique := fun _ _ h => Sum.inr.inj (s.unique h)
  next := s.next
  code i := s.code (.inr i)

def body (s : Place (.loop c p)) : Place p where
  localPC i := s.localPC (.inr i)
  unique := fun _ _ h => Sum.inr.inj (s.unique h)
  next := internal (s.localPC (.inl ()))
  code i := s.code (.inr i)

end Place
end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
