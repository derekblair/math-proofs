import MathProofs.DyadicRank.StoredCutRect

/-! The two oriented costs use different widths. A path down the
tree retains only previous ranks directed away from that path. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset
variable {I : Type} {n p b h q : ℕ} [Fact q.Prime] {N : Fin n → List (Fin n)}

def span (k r : ℕ) := k+r+r+1

def spend (N : Fin n → List (Fin n)) (c : Fin n → ℕ) (p : ℕ) :
    ℕ → List (Fin n) → ℕ → ℕ
  | 0, _, _ => 1
  | d+1, vs, k =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let i := rank N s t
    let j := rank N t s
    spend N c p d (left vs) (k+i) + spend N c p d (right vs) (k+j) + 1 +
      hybridCost s t c p (span k i) + 1 + hybridCost t s c p (span k j) + 1

theorem split_rect {K : Type} [CommRing K] (F : Fin n → Fin n → K)
    (vs : List (Fin n)) (hn : vs.Nodup) :
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    rect F vs.toFinset vs.toFinset = rect F s s + rect F t t + rect F s t + rect F t s := by
  have hj := (shores hn).2.2
  simp only [Hier.partition vs,rect,sum_union hj,sum_add_distrib]
  abel

set_option maxHeartbeats 1600000 in
theorem tree (hq : q ≤ 2^b) (u v : Fin n → RingAt I q)
    (hu : ∀ x, Can ∅ 0 (u x)) (hv : ∀ y, Can ∅ 0 (v y))
    (zs : List (Fin n → RingAt I q)) (hl : zs.length ≤ p) (hz : ∀ z ∈ zs, ∀ x, Can ∅ h (z x))
    (d : ℕ) (vs : List (Fin n)) (k : ℕ) (hn : vs.Nodup) (hd : vs.length ≤ 2^d)
    (hg : q.Coprime (Sparse.common N d vs)) (ho : Outside N (4*b+1) h k vs.toFinset zs) :
    Can ∅ (spend N (price N (4*b+1) h) p d vs k)
      (rect (summand N u v zs) vs.toFinset vs.toFinset) := by
  induction d generalizing vs k with
  | zero =>
    have hs := vs.toFinset_card_le.trans (show vs.length ≤ 1 by simpa using hd)
    have he : rect (summand N u v zs) vs.toFinset vs.toFinset = 0 := by
      refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
      simp [summand,card_le_one.mp hs x hx y hy]
    rw [he,spend]
    exact zero _
  | succ d ih =>
    obtain ⟨hnl,hnr,hj⟩ := shores hn
    obtain ⟨hgl,hgr,ha,hb⟩ := split_host I hq N d vs hg
    rw [pow_succ] at hd
    have hdl : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have hdr : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    rw [Hier.partition vs] at ho
    have hor := ho
    rw [union_comm] at hor
    have h₁ := ih _ _ hnl hdl hgl (descend hj ha hz ho)
    have h₂ := ih _ _ hnr hdr hgr (descend hj.symm hb hz hor)
    have h₃ := orient hj u v hu hv zs hl (across hj ha hz ho)
    have h₄ := orient hj.symm u v hu hv zs hl (across hj.symm hb hz hor)
    rw [split_rect _ vs hn,spend]
    exact ((h₁.add h₂).add h₃).add h₄

end DyadicRank.StoredCut
