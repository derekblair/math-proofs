import MathProofs.HasseJump.RankSchedule
import MathProofs.HasseJump.ScheduleSearch

/-! # The first successful terminal search supports every score window -/
namespace HasseJump.Sheets
open Finset Frontier HasseTreedepth Param
open Frontier.Transfer.Traversal

variable {V : Type} [DecidableEq V] [Fintype V]
  (p : Rule V) (w : Weight V) (H : Finset ℤ) (span : Spans w H)
  (xs : List V) (tot : ∀ x, x ∈ xs) (nd : xs.Nodup)
  (G : V → V → Prop) [DecidableRel G] {t : ℕ}

include tot nd span in
theorem build_sound (pick : ℕ → Finset V → Finset V → Finset V × Finset V)
    (fuel : ℕ) (D B : Finset V) (bd : B ⊆ D) (small : B.card ≤ 4*(t+1))
    (passed : passes xs G pick (t+1) fuel D B = true) :
    let s := buildWith xs pick (t+1) fuel D B
    Sound p w H G s D ∧ ∀ x ∈ B, x ∈ s.root := by
  have listed_set (A : Finset V) : (listing xs A).toFinset = A := by
    ext x
    exact List.mem_toFinset.trans (listed xs tot A x)
  have tip (A B : Finset V) (u : B ⊆ A) :
      Sound p w H G (.tip (listing xs A)) A ∧ ∀ x ∈ B, x ∈ listing xs A :=
    ⟨sound_leaf p w H span (nd.filter _) (listed_set A),
      fun x hx => (listed xs tot A x).mpr (u hx)⟩
  induction fuel generalizing D B with
  | zero => exact tip D B bd
  | succ fuel ih =>
    rw [buildWith]
    split
    · exact tip D B bd
    rename_i big
    rw [passes,ite_eq_right big] at passed
    let W := marks xs (t+1) D B
    obtain ⟨bw,wd,wc⟩ := marks_spec xs tot nd (t+1) D B bd small (by omega)
    let S := (pick (t+1) D W).1
    let A := (pick (t+1) D W).2
    simp only [Bool.and_eq_true] at passed
    obtain ⟨cut,pl,pr⟩ := passed
    simp only [good,decide_eq_true_eq] at cut
    obtain ⟨sz,ad,cl,sa,sb⟩ := cut
    change S.card ≤ t+1 at sz
    change ClosedIn G (D \ S) A at cl
    let T := D ∩ S
    let X := W ∪ T
    let L := A ∪ T
    let R := ((D \ S) \ A) ∪ T
    obtain ⟨bx,xd,_,cover,meet,edge,left,right,_⟩ :=
      split_bounds G bd small bw wd wc sz ad cl sa sb
    obtain ⟨sl,bl⟩ := ih L (L ∩ X) inter_subset_left left pl
    obtain ⟨sr,br⟩ := ih R (R ∩ X) inter_subset_left right pr
    exact ⟨sound_fork p w H span (nd.filter _) (listed_set X) (listed xs tot L)
      xd cover meet edge sl bl sr br,fun x hx => (listed xs tot X x).mpr (bx hx)⟩

include tot nd span in
theorem accepted_sound (passed : accepts xs G t = true) :
    Sound p w H G (terminalSchedule xs G t) univ := by
  have e : xs.toFinset = univ := by ext x; simp [tot]
  have a := (build_sound p w H span xs tot nd G (t := t) (terminalCut xs G)
    xs.length xs.toFinset ∅ (empty_subset _) (by simp) passed).1
  have h : Sound p w H G (terminalSchedule xs G t) xs.toFinset := a
  rwa [e] at h

def selected (P : Poset) :=
  terminalSchedule (List.finRange P.code.N) (Covers P.code.rel) (guess P.code)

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
