import MathProofs.HasseJump.PatternCost

/-! # List interfaces for the terminal separator search -/
namespace HasseJump.Frontier
open HasseTreedepth Param
variable {V α : Type} [DecidableEq V] [Code α] {M : CostModel}

/-- Restore the vertex order after adjoining fresh marks to the interface.
The interface list is required to have no repeats in the refinement theorem. -/
def markList (xs : List V) (k : ℕ) (D B : List V) :=
  let fresh := listing xs (D.toFinset \ B.toFinset)
  listing xs (B ++ fresh.take (4*k+1-B.length)).toFinset

theorem markList_eq (xs : List V) (k : ℕ) (D B : List V) (nd : B.Nodup) :
    markList xs k D B = listing xs (marks xs k D.toFinset B.toFinset) := by
  simp [markList,marks,List.toFinset_card_of_nodup nd]

theorem markList_length (xs : List V) (tot : ∀ x, x ∈ xs) (nd : xs.Nodup)
    (k : ℕ) (D B : List V) (nb : B.Nodup) (bd : B.toFinset ⊆ D.toFinset)
    (small : B.toFinset.card ≤ 4*k) (big : 5*k+1 < D.toFinset.card) :
    (markList xs k D B).length = 4*k+1 := by
  rw [markList_eq xs k D B nb, list_size xs tot nd]
  exact (marks_spec xs tot nd k _ _ bd small big).2.2

def screened (l : List V) := (assignments l).filter (smallSides l.length)

theorem screened_cut (xs : List V) (tot : ∀ x, x ∈ xs) (nd : xs.Nodup)
    (G : V → V → Prop) [DecidableRel G] (k : ℕ) (D B : List V) (nb : B.Nodup) :
    let W := marks xs k D.toFinset B.toFinset
    ((screened (markList xs k D B)).findSome? (tryPattern xs G k D.toFinset W)).getD (∅,∅) =
      terminalCut xs G k D.toFinset W := by
  dsimp only
  rw [markList_eq xs k D B nb,screened,list_size xs tot nd,tryPattern_filter]
  rfl

variable {L D B : α → List ℕ} {K : α → ℕ}

theorem pts_prefix (l : PTS M L) (k : PTS M K) :
    PTS M fun a => (L a).take (K a) := by
  have n := k.sub (k.sub (PTS.length' l))
  refine (PTS.map₂ (F := fun a i => (L a).getD i 0) (PTS.range' n) (PTS.getD' (pts_up l) PTS.snd 0)).of_eq fun a => ?_
  apply List.ext_getElem
  · simp only [List.length_take,List.length_map,List.length_range]
    omega
  · intro i h₁ h₂
    simp only [List.length_take,List.length_map,List.length_range] at h₁ h₂
    have hi : i < (L a).length := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem pts_difference (l : PTS M L) (d : PTS M D) (b : PTS M B) :
    PTS M fun a => listing (L a) ((D a).toFinset \ (B a).toFinset) := by
  refine (PTS.filter₂ (P := fun a x => decide (x ∈ (D a).toFinset) && !decide (x ∈ (B a).toFinset)) l ((pts_inList (pts_up d) PTS.snd).and'
    (pts_inList (pts_up b) PTS.snd).not')).of_eq fun a => ?_
  simp [listing]

theorem pts_markList (l : PTS M L) (k : PTS M K) (d : PTS M D) (b : PTS M B) :
    PTS M fun a => markList (L a) (K a) (D a) (B a) :=
  pts_listing l (PTS.append' b (pts_prefix (pts_difference l d b)
    ((((PTS.const 4).mul k).add (PTS.const 1)).sub (PTS.length' b))))

theorem pts_screenedMarks {J : α → ℕ} (l : PTS M L) (k : PTS M K) (d : PTS M D) (b : PTS M B)
    (bound : ∀ a, (markList (L a) (K a) (D a) (B a)).length ≤ J a)
    {N : α → ℕ} (n : PTS M N) (pad : ∀ a, 3^(J a) ≤ N a) :
    PTS M fun a => screened (markList (L a) (K a) (D a) (B a)) := by
  let q : α → Trials ℕ := fun a =>
    ⟨(markList (L a) (K a) (D a) (B a),N a),
      (Nat.pow_le_pow_right (by decide) (bound a)).trans (pad a)⟩
  have h : PTS M q := ((pts_markList l k d b).pair n).recode fun _ => rfl
  exact h.comp pts_trials

end HasseJump.Frontier
