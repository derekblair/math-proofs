import MathProofs.DyadicRank.StoredBuildGap

/-! At arity three the same allowance separates the compilers on
an unbounded sequence. Both the depth and the permitted field
width grow. The comparison concerns the specified walk reference. -/
noncomputable section
namespace DyadicRank.StoredBuild
open StoredChain.Gap (hostList)
open StoredOrder (natural)
open StoredPhysical (Valid)
open StoredSynth (baseline)
open MomentLocal (quota)

theorem gap_depth (k : ℕ) : depth (natural (3*2^k)) = k+2 := by
  rw [depth,Arena.length_eq]
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    rw [pow_add,Nat.mul_comm (2^k)]
    exact Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)
  · have hl : 2^(k+1) < 3*2^k := by
      rw [pow_succ,Nat.mul_comm (2^k)]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) k)
    have ht := Nat.le_pow_clog (by decide : 1 < 2) (3*2^k)
    change k+1 < Nat.clog 2 (3*2^k)
    exact lt_of_not_ge fun h => hl.not_ge (ht.trans (Nat.pow_le_pow_right (by decide) h))

set_option maxHeartbeats 1200000 in
theorem gap_step (u : ℕ) :
    13*coefficient (64+u+1+2) 3 (64+u+1) ≤ 13*coefficient (64+u+2) 3 (64+u)*2 := by
  let slack := 116688*u^4 + 31930080*u^3 + 3273384816*u^2 + 149005972128*u + 2541163331031
  refine (Nat.le_add_right _ slack).trans_eq ?_
  unfold slack coefficient leafRate rowRate StoredCut.unit StoredCut.stretch
  rw [show StoredCut.grow 3 2 = 23 by decide,show StoredCut.multiplier 3 = 51 by decide]
  ring

theorem gap_cutoff (u : ℕ) :
    13*coefficient (64+u+2) 3 (64+u) < 2^(64+u) := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [Nat.add_succ 64 u,pow_succ]
    exact (gap_step u).trans_lt (Nat.mul_lt_mul_of_pos_right ih (by decide))

theorem same_limit (u : ℕ) :
    let k := 64+u
    let N := hostList (3*2^k)
    let o := natural (3*2^k)
    let L := quota (3*2^k) (Arena.entries N) 1 3 * coefficient (depth o) 3 k
    Missed N 3 L ∧ ∀ q : Radix.PrimeTape.Entry, q.val ≤ 2^k →
      let P := family o N 3 1 k q
      Valid N L q.val P ∧ P.code.length < (baseline N 3).code.length := by
  let k := 64+u
  let c := coefficient (depth (natural (3*2^k))) 3 k
  have hc : 13*c < 2^k := by
    unfold c
    rw [gap_depth]
    exact gap_cutoff u
  have hm : 3 ≤ 2^k :=
    (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (show 2 ≤ k by unfold k; omega))
  obtain ⟨_,_,ho,hs⟩ := reverse_arc c (le_refl 3) hm hc
  rw [Nat.mul_comm c] at ho
  refine ⟨ho,fun q hq => ?_⟩
  have hv := hs k q hq
  exact ⟨hv,hv.2.2.1.trans_lt ho.2.2.1⟩

end DyadicRank.StoredBuild
