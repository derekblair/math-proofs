import MathProofs.DyadicRank.StackSurvey
import MathProofs.DyadicRank.ProjectionTree

/-! Control space for the direct projection. A repeated plan leaves
only its unvisited suffix pending, independently of the repeat count. -/
namespace DyadicRank.Shared
open BufferStack

theorem tensor_pending (j : ℕ) : pending (tensorPlan j) ≤ 2*j+1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h := pending_copies (tensorPlan j) 48
    rw [tensorPlan,pending]
    omega

theorem crop_pending {d m : ℕ} (hd : d ≤ 2^m) : pending (cropPlan d) ≤ 2*m+2 := by
  have h : Nat.clog 4 d ≤ m :=
    Nat.clog_le_of_le_pow (hd.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) m))
  have ht := tensor_pending (Nat.clog 4 d)
  rw [cropPlan,pending]
  omega

theorem inverse_pending (m : ℕ) : pending (inversePlan m) ≤ 4*m+4 := by
  induction m with
  | zero => decide
  | succ m ih =>
    let c := cropPlan (2^(m+1))
    have hc : pending c ≤ 2*(m+1)+2 := crop_pending (m := m+1) le_rfl
    have ha := pending_copies c 2
    have hb := pending_copies c 12
    have hu := pending_copies (.seq (inversePlan m) (BufferStack.copies c 2)) 3
    change pending (BufferStack.copies (.seq (inversePlan m) (BufferStack.copies c 2)) 3) ≤
      max (pending (inversePlan m)+1) (pending (BufferStack.copies c 2))+1 at hu
    dsimp only [c] at hc ha hb hu
    simp only [inversePlan,pending]
    omega

theorem projection_pending (x s : ℕ) : pending (projectionPlan x s) ≤ 4*Nat.clog 2 s+6 := by
  have hi := inverse_pending (Nat.clog 2 s)
  have hc := crop_pending (Nat.le_pow_clog (by decide : 1 < 2) s)
  have ha := pending_copies (cropPlan s) (triples x s)
  simp only [projectionPlan,pending]
  omega

end DyadicRank.Shared

noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open BufferStack (pending peak)
open Arena Finset

variable {n d L : ℕ} {xs vs : List (Fin n)}

/-- This limit depends only on the host size and the remaining depth. -/
def continuations (n d : ℕ) := 2*d + 4*Nat.clog 2 n + 6

theorem continuations_depth (o : Order (Fin n)) :
    continuations n (depth o) = 6*Nat.clog 2 n + 6 := by
  rw [continuations,depth,length_eq]
  omega

theorem frame_limits (a : Slice L xs) :
    peak (frames a) ≤ Shared.capacity n n ∧ pending (frames a) ≤ 4*Nat.clog 2 n+6 := by
  let s := keys a.z.ids
  have hx : s.card ≤ xs.toFinset.card := by
    simpa only [Fintype.card_coe] using card_le_univ s
  have hn : xs.toFinset.card ≤ n := by simpa using card_le_univ xs.toFinset
  have hs := hx.trans hn
  exact ⟨(Shared.projection_peak hx).trans (Shared.capacity_mono hn hs),
    (Shared.projection_pending xs.toFinset.card s.card).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.clog_mono_right 2 hs)) 6)⟩

/-- The limits do not require the rank or a proof of screening. -/
theorem layout_limits (g : Guide L d vs) :
    peak (layout d vs g).1 ≤ Shared.capacity n n ∧
      pending (layout d vs g).1 ≤ continuations n d := by
  induction d generalizing vs with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨pl,tl⟩ := ih g.1
    obtain ⟨pu,tu⟩ := ih g.2.1
    obtain ⟨px,tx⟩ := frame_limits g.2.2.1
    obtain ⟨py,ty⟩ := frame_limits g.2.2.2
    simp only [layout,peak,pending]
    refine ⟨max_le (max_le pl pu) (max_le px py),?_⟩
    unfold continuations at tl tu ⊢
    omega

def surveyDirectory (g : Guide L d vs) :=
  BufferStack.survey (Shared.pointer n) (Shared.capacity n n) (continuations n d)
    (layout d vs g).1

theorem surveyDirectory_spec (g : Guide L d vs) :
    let p := (layout d vs g).1
    surveyDirectory g = some (peak p,BufferStack.controlCost (Shared.pointer n) p) := by
  obtain ⟨hp,ht⟩ := layout_limits g
  have hw : Shared.capacity n n < 2^Shared.pointer n :=
    Nat.le_pow_clog (by decide) (Shared.capacity n n+1)
  exact BufferStack.survey_spec hw _ ht hp

end DyadicRank.Cache.Slots.Deferred.Direct
