import MathProofs.DyadicRank.MomentPeelRepeat
import MathProofs.DyadicRank.MomentPeelObstruction

/-! A fixed point has a local witness at each nonempty row.
This characterization also works on asymmetric lists. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentIsland (part)
open MomentTwin (Undirected)
open Route (Input)
variable {n : ℕ} {N : Input n} {x : Fin n}

theorem no_diff (h : ¬ Diff N x) : Uniform N x := by
  have sub (a : Fin n) (ha : a ∈ N x) (b : Fin n) (hb : b ∈ N x)
      (u : Fin n) (hu : u ∈ N a) : u ∈ N b := by
    by_contra hv
    exact h ⟨a,ha,b,hb,u,hu,hv⟩
  intro a ha b hb
  ext u
  rw [List.mem_toFinset,List.mem_toFinset]
  exact ⟨sub a ha b hb u,sub b hb a ha u⟩

theorem blocked_iff (N : Input n) : Blocked N ↔ side N true = N := by
  constructor
  · intro h
    refine idle (N := N) (f := colour N) false ?_
    intro hl
    obtain ⟨x,hx,he⟩ := (live_iff N _ false).mp hl
    obtain ⟨hu,hv⟩ := (peel_iff N x).mp hx
    rcases h x he with hd | ⟨a,ha,hd⟩
    · exact differs hd hu
    · exact differs hd (hv a ha)
  · intro he x hx
    by_contra h
    have hu : Uniform N x := no_diff fun hd => h (Or.inl hd)
    have hv : ∀ a ∈ N x, Uniform N a :=
      fun a ha => no_diff fun hd => h (Or.inr ⟨a,ha,hd⟩)
    have hc := (peel_iff N x).mpr ⟨hu,hv⟩
    exact hx ((congrFun he x).symm.trans (by simp [side,part,hc]))

theorem exhausted (hu : Undirected N) : Blocked (side N true) :=
  (blocked_iff _).mpr (same_residual hu (eligible hu))

end DyadicRank.MomentPeel
