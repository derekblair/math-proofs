import MathProofs.HasseJump.BagLeafImprove
import MathProofs.HasseJump.BagLeafAdhesionMinor
import MathProofs.HasseJump.BagLeafAdhesionSize

/-! # Combining improvement and contractions at the same width

Only the minor model uses the improved graph. The local target is the
original graph completed on its adhesions. Even one certified local
failure suffices to reject a trial on the original graph.
-/

namespace HasseJump.Frontier.Detour.Leaf.Improve
open Finset Guide Direction

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {d : GuideTree n}
  {maps : Area n → Fin n → Fin n}

def checkAt (G : Fin n → Fin n → Bool) (k : ℕ) (d : GuideTree n)
    (maps : Area n → Fin n → Fin n) :=
  let H := improve G k
  let F := fillAdhesions G d
  decide (∀ U ∈ d.bags, checkMinor H F U (maps U) = true)

theorem checked_iff (sym : ∀ x y, G x y = G y x)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G)
    (pass : checkAt G k d maps = true) :
    (∃ g, stitchGuide G k d = some g) ↔ TreewidthLE (fun x y => G x y = true) k := by
  rw [stitchGuide_iff sym link all edges]
  refine ⟨Exact.Completion.restrictWidth (fun _ _ e => fillAdhesions_iff.mpr (.inl e)),?_⟩
  intro w
  rw [fillAdhesions_width link all edges]
  intro U m
  rw [checkAt,decide_eq_true_eq] at pass
  exact ((checkMinor_iff (improve_sym sym)).mp (pass U m)).width
    (improve_sym sym) (improve_width.mpr w)

theorem forced_iff (sym : ∀ x y, G x y = G y x)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G)
    (cl : CliqueAdhesions (improve G k) d ∅) :
    (∃ g, stitchGuide G k d = some g) ↔ TreewidthLE (fun x y => G x y = true) k := by
  rw [stitchGuide_iff sym link all edges]
  refine ⟨Exact.Completion.restrictWidth (fun _ _ e => fillAdhesions_iff.mpr (.inl e)),?_⟩
  intro w
  refine Exact.Completion.restrictWidth ?_ (improve_width.mpr w)
  intro a b e
  rcases fillAdhesions_iff.mp e with old | ⟨ne,S,m,i,j⟩
  · exact improve_iff.mpr (.inl old)
  exact cl S m a i b j ne

def obstruction (G : Fin n → Fin n → Bool) (k : ℕ) (d : GuideTree n)
    (maps : Area n → Fin n → Fin n) :=
  let H := improve G k
  let F := fillAdhesions G d
  decide (∃ U ∈ d.bags, checkMinor H F U (maps U) = true ∧
    (smallRoot F U ∅ k).isNone = true)

theorem obstruction_sound (sym : ∀ x y, G x y = G y x)
    (h : obstruction G k d maps = true) : ¬ TreewidthLE (fun x y => G x y = true) k := by
  intro w
  rw [obstruction,decide_eq_true_eq] at h
  obtain ⟨U,_,pass,miss⟩ := h
  have localWidth := ((checkMinor_iff (improve_sym sym)).mp pass).width
    (improve_sym sym) (improve_width.mpr w)
  have piece := localPiece_of_width (P := ∅) localWidth (by simp)
  obtain ⟨t,p⟩ := piece
  obtain ⟨_,e⟩ := smallRoot_exists (fillAdhesions_sym sym) p.linked p.names p.covers p.small (empty_subset _)
  rw [e] at miss
  contradiction

theorem obstruction_of_checked (sym : ∀ x y, G x y = G y x)
    (pass : checkAt G k d maps = true) (miss : stitchGuide G k d = none) :
    obstruction G k d maps = true := by
  rw [obstruction,decide_eq_true_eq]
  rw [checkAt,decide_eq_true_eq] at pass
  by_contra no
  have widths : LocalWidths (fillAdhesions G d) k d := by
    intro U m
    cases e : smallRoot (fillAdhesions G d) U ∅ k with
    | none => exact (no ⟨U,m,pass U m,by simp [e]⟩).elim
    | some g =>
      obtain ⟨l,a,c,s,_⟩ := smallRoot_some (fillAdhesions_sym sym) e
      obtain ⟨t,lt,all,sm,sub⟩ := restore_isolates l s univ
      rw [union_eq_right.mpr (subset_univ _)] at all
      have cov : t.Covers (induced (fillAdhesions G d) U) := by
        intro x _ y _ edge
        obtain ⟨i,j,f⟩ := induced_iff.mp edge
        obtain ⟨W,h,b⟩ := c x (a.symm ▸ i) y (a.symm ▸ j) f
        exact ⟨W,sub h,b⟩
      obtain ⟨D,_⟩ := GuideTree.decomposition (R := fun x y => induced (fillAdhesions G d) U x y = true)
        (fun _ _ h => h) lt all cov sm
      exact ⟨D⟩
  obtain ⟨g,e⟩ := weave_complete (fillAdhesions_sym sym) complete_adhesions widths
  unfold stitchGuide at miss
  rw [miss] at e
  contradiction

end HasseJump.Frontier.Detour.Leaf.Improve
