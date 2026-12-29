import MathProofs.DyadicRank.StoredBuildCrossSize

/-! Compare the emitted syntax to the older data-dependent
allowance, including its actual directed ranks along each path. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset
open Route (Input)
open StoredJet (Site)
open StoredCut (price rank spend)
variable {n p q h : ℕ} [Fact q.Prime]

set_option maxHeartbeats 1600000 in
theorem tree_spec (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n)
    (zs : List (Row n (Site n p))) (hl : zs.length ≤ p) (hz : ∀ z ∈ zs, BoundedRow h z)
    (d : ℕ) (vs : List (Fin n)) (k l : ℕ) (C : Carry n (Site n p))
    (hk : k ≤ l) (hc : Stock N (6*b+1) h C) :
    (tree q b N zs d vs k C).Simple ∧
    (tree q b N zs d vs k C).cost ≤ 4*spend N (price N (6*b+1) h) p d vs l := by
  induction d generalizing vs k l C with
  | zero => exact ⟨True.intro,by rw [tree,Block.cost,spend]; decide⟩
  | succ d ih =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    obtain ⟨hu,hu'⟩ := factors_spec (q := q) (Site n p) b N s t
    obtain ⟨hw,hw'⟩ := factors_spec (q := q) (Site n p) b N t s
    obtain ⟨hl₁,h₁⟩ := ih (left vs) _ _ _ (Nat.add_le_add hk hu) (hc.child_ok t hu')
    obtain ⟨hl₂,h₂⟩ := ih (right vs) _ _ _ (Nat.add_le_add hk hw) (hc.child_ok s hw')
    obtain ⟨hl₃,h₃⟩ := cross_spec zs hl hz hc hu' (Nat.succ_pos _) hk hu
    obtain ⟨hl₄,h₄⟩ := cross_spec zs hl hz hc hw' (Nat.succ_pos _) hk hw
    rw [tree]
    refine ⟨⟨⟨hl₁,hl₂⟩,hl₃⟩,hl₄⟩,?_⟩
    rw [Block.cost,Block.cost,Block.cost,spend]
    unfold s t at h₁ h₂ h₃ h₄
    omega

end DyadicRank.StoredBuild
