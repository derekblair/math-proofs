import MathProofs.Erdos151.RamseySevenCover

/-! Remove the second ordering of each distinct pair from the remaining tests. -/
namespace Erdos151

/-- A permutation preserves both the residual pair degrees and the initial packed key. -/
theorem Cnt.Group.perm {m t : ℕ} {r v ts us : List ℕ}
    (h : Cnt.Group m t r v ts) (p : ts.Perm us) : Cnt.Group m t r v us := by
  have through : Cnt.through ts = Cnt.through us :=
    funext fun a => (p.filter (fun b => Prof.hasBit b a)).length_eq
  have deg : Cnt.degs r v ts = Cnt.degs r v us := by
    unfold Cnt.degs
    rw [through]
  have base : Cnt.base t v ts = Cnt.base t v us := by
    unfold Cnt.base
    rw [(p.map (fun b => (256 : ℕ) ^ b)).sum_eq]
  unfold Cnt.Group at *
  rwa [← deg, ← base]

/-- Check a pair only in nondecreasing mask order. -/
def Cnt.OrderedRemaining37 : Prop :=
  ∀ v ∈ Vec.sorted 19, ∀ i ts, Cnt.ExcessTwo ts → ts.Pairwise (· ≤ ·) →
    ¬ Cnt.Checked37 v ts → Cnt.Group 262 7 (Cnt.seven i) v ts

theorem Cnt.OrderedRemaining37.remaining (h : Cnt.OrderedRemaining37) : Cnt.Remaining37 := by
  intro v hv i ts he hn
  rcases he with ⟨c, hc, rfl⟩ | ⟨c, d, hc, hd, rfl⟩
  · exact h v hv i _ (.inl ⟨c, hc, rfl⟩) (by simp) hn
  rcases le_total (Finset.mask c) (Finset.mask d) with le | le
  · exact h v hv i _ (.inr ⟨c, d, hc, hd, rfl⟩) (by simp [le]) hn
  apply Cnt.Group.perm (ts := [Finset.mask d, Finset.mask c]) _ (List.Perm.swap _ _ [])
  by_cases checked : Cnt.Checked37 v [Finset.mask d, Finset.mask c]
  · exact checked.group i
  · exact h v hv i _ (.inr ⟨d, c, hd, hc, rfl⟩) (by simp [le]) checked

end Erdos151
