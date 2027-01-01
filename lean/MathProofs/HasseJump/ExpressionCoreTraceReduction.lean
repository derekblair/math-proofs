import MathProofs.HasseJump.ExpressionCoreTraceSearch
import MathProofs.HasseJump.ExpressionCorePrune

/-! # Which partial traces remain to be generated?

Combine three sound tests. No hint is needed for a support whose
rank alone admits few sides. No call is needed on a component or
quotient with a successful test.
-/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Slots.Syntax
open Exterior (Fast Tapes)
open Profiles (width quotient)
open Parts (part)

def pick (a b : Bool × Source) := (a.1 || b.1,bif a.1 then a.2 else b.2)

private theorem sound_pick {d : Bool} {a b : Screen} (l : Sound d a) (r : Sound d b) :
    Sound d (fun p => pick (a p) (b p)) := by
  intro p h
  simp only [pick] at h ⊢
  cases e : (a p).1 with
  | true => exact l p e
  | false =>
    rw [e,Bool.false_or] at h
    exact r p h

private theorem fast_pick {M : CostModel} {d : Bool} {a b : Screen}
    (l : Fast M d (fun _ => True) a) (r : Fast M d (fun _ => True) b) :
    Fast M d (fun _ => True) (fun p => pick (a p) (b p)) := by
  have f : PTS M fun z : (Bool × Source) × (Bool × Source) => pick z.1 z.2 :=
    (PTS.fst.fst'.or' PTS.snd.fst').pair (PTS.cond' PTS.fst.fst' PTS.fst.snd' PTS.snd.snd')
  exact (l.pair r).post f

variable (d : Bool) (e : ℕ) (X : Poset → List ℕ) (H : Poset → Hints) (p : Poset)

def screen := pick (Prune.screen d p) (pick (refined d e X p) (inspect d e X H p))

theorem screen_sound : Sound d (screen d e X H) :=
  sound_pick (Prune.sound d) (sound_pick (refined_sound d e X) (inspect_sound d e X H))

variable {M : CostModel}

theorem screen_time (x : Fast M d (fun _ => True) X) (h : Fast M d (fun _ => True) H) :
    Fast M d (fun _ => True) (screen d e X H) := by
  have prune : Fast M d (fun _ => True) (Prune.screen d) :=
    (Exterior.fast_input M d (fun _ => True)).post (Prune.pts_screen d)
  exact fast_pick prune (fast_pick (refined_time d e X x) (inspect_time d e X H x h))

theorem survivor (h : Reduced (screen d e X H) p) :
    Reduced (refined d e X) p ∧ Prune.passes d p = false ∧
    3 < (enhanced d e X H p).1 ∧
    allowance d e p < mass p ((enhanced d e X H p).1-1) ∧
    ¬ CoversTerm d e p (H p) 3 := by
  have bit := h.2.2
  simp only [screen,pick,Bool.or_eq_false_iff,Prune.screen] at bit
  have no := mt (inspect_iff d e X H p).mpr (Bool.eq_false_iff.mp bit.2.2)
  have big := lt_of_not_ge (fun a => no (.inl a))
  exact ⟨⟨h.1,h.2.1,bit.2.1⟩,bit.1,big,lt_of_not_ge (fun a => no (.inr a)),
    fun c => big.not_ge (enhanced_le d e X H p c)⟩

theorem obstruction (h : Reduced (screen d e X H) p) :
    ∃ S : Finset (Fin p.code.N), S.Nonempty ∧ ∀ x ∈ S, ¬ Prune.Removable d p S x :=
  ⟨_,Prune.failure d p (survivor d e X H p h).2.1⟩

theorem unrestricted_iff (x : Fast M d (fun _ => True) X) (h : Fast M d (fun _ => True) H) :
    Tapes M d (fun _ => True) id ↔ TraceProblem d e M (Reduced (screen d e X H)) :=
  (reduction (screen_sound d e X H) (screen_time d e X H x h)).trans (trace_iff d e M _)

/-- The fixed test can start without any membership advice. -/
theorem bare_iff (M : CostModel) :
    Tapes M d (fun _ => True) id ↔
      TraceProblem d e M (Reduced (screen d e natural (fun _ => []))) :=
  unrestricted_iff d e natural (fun _ => []) (natural_time d M)
    ((Exterior.fast_input M d (fun _ => True)).post (PTS.const []))

def Local :=
  ∀ i < p.code.N, let q := part p i
    (screen d e X H q).1 = false → (screen d e X H (quotient q)).1 = false →
      (enhanced d e X H (quotient q)).1 ≤ width d p

theorem local_exact (x : Fast M d (fun _ => True) X) (h : Fast M d (fun _ => True) H) :
    Tapes M d (Local d e X H) id := by
  have cost := restore_fast (screen_time d e X H x h)
    (restrict_fast (enhanced_time d e X H x h) (fun _ _ => trivial))
  refine from_parts (restrict_fast cost ?_) ?_
  · rintro _ ⟨q,_,i,hi,rfl⟩
    exact ⟨q,trivial,i,hi,rfl⟩
  intro q ok i hi
  refine restore_fits (screen_sound d e X H) _ (Parts.width_part q i d) ?_
  exact fun m n => ⟨_,ok i hi m n,(enhanced_spec d e X H _).2.2⟩

theorem local_of_hints (h : ∀ i < p.code.N, let q := part p i
    (screen d e X H q).1 = false → (screen d e X H (quotient q)).1 = false →
      ∃ j ≤ width d p, CoversTerm d e (quotient q) (H (quotient q)) j) :
    Local d e X H p := by
  intro i hi q m n
  obtain ⟨j,le,ok⟩ := h i hi m n
  exact (enhanced_le d e X H (quotient q) ok).trans le

end HasseJump.Clique.Search.Cores.Traces
