import MathProofs.HasseJump.RankSchedule
import MathProofs.HasseJump.ScheduleSearch
import MathProofs.HasseJump.ScheduleRegions

/-! # The first successful terminal search supports every score window -/
namespace HasseJump.Sheets
open Finset Frontier HasseTreedepth Param
open Frontier.Transfer.Traversal

variable {V : Type} [DecidableEq V] [Fintype V]
  (p : Rule V) (w : Weight V) (H : Finset ℤ) (span : Spans w H)
  (xs : List V) (tot : ∀ x, x ∈ xs) (nd : xs.Nodup)
  (G : V → V → Prop) [DecidableRel G] {t : ℕ}

include span in
theorem sound_of_regions {R : V → V → Prop} {s : Frontier.Schedule V} {D : Finset V}
    (h : Regions R s D) : Sound p w H R s D := by
  induction h with
  | leaf nd eq => exact sound_leaf p w H span nd eq
  | join nb bx ml xd cover meet edge _ bl _ br il ir =>
    exact sound_fork p w H span nb bx ml xd cover meet edge il bl ir br

include tot nd span in
theorem build_sound (pick : ℕ → Finset V → Finset V → Finset V × Finset V)
    (fuel : ℕ) (D B : Finset V) (bd : B ⊆ D) (small : B.card ≤ 4*(t+1))
    (passed : passes xs G pick (t+1) fuel D B = true) :
    let s := buildWith xs pick (t+1) fuel D B
    Sound p w H G s D ∧ ∀ x ∈ B, x ∈ s.root := by
  obtain ⟨shape,boundary⟩ := build_regions xs tot nd G (t := t) pick fuel D B bd small passed
  exact ⟨sound_of_regions p w H span shape,boundary⟩

include tot nd span in
theorem accepted_sound (passed : accepts xs G t = true) :
    Sound p w H G (terminalSchedule xs G t) univ :=
  sound_of_regions p w H span (accepted_regions xs tot nd G passed)

def selected (P : Poset) :=
  terminalSchedule (List.finRange P.code.N) (Covers P.code.rel) (guess P.code)

theorem selected_regions (P : Poset) : Regions (Covers P.code.rel) (selected P) univ :=
  accepted_regions (List.finRange P.code.N) (by simp) (List.nodup_finRange _)
    (Covers P.code.rel) (guess_spec P).2

/-- A single schedule suffices, including for contradictory decisions. -/
theorem selected_sound (P : Poset) (a : Rule (Fin P.code.N)) (v : Weight (Fin P.code.N))
    (J : Finset ℤ) (cover : Spans v J) :
    Sound a v J (Covers P.code.rel) (selected P) univ :=
  accepted_sound a v J cover (List.finRange P.code.N) (by simp) (List.nodup_finRange _)
    (Covers P.code.rel) (guess_spec P).2

theorem selected_size (P : Poset) :
    guess P.code ≤ treewidth (HasseAdj P.code.rel) ∧
      ∃ n ≤ P.code.N, (selected P).Fits (5*(guess P.code+1)+1) n := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  have h := (terminalSchedule_checked (List.finRange P.code.N) (by simp)
    (List.nodup_finRange _) P.code.rel (guess_spec P).2).1
  exact ⟨(guess_spec P).1,by simpa only [selected,List.length_finRange] using h⟩

end HasseJump.Sheets
