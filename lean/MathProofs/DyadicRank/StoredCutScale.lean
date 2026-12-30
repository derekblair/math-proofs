import MathProofs.DyadicRank.StoredCutProfile

/-! A large rank in a short interval need not affect the estimate
on longer intervals. Once the direct calculation fits, every
descendant can use it, even when the inherited width keeps growing. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset
variable {n p k r a D A H : ℕ} {N : Fin n → List (Fin n)}

def Coarse (N : Fin n → List (Fin n)) (a D H : ℕ) : ℕ → List (Fin n) → Prop
  | 0, _ => True
  | d+1, vs =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    (H < (vs.length+1)*D → rank N s t ≤ a ∧ rank N t s ≤ a) ∧
      Coarse N a D H d (left vs) ∧ Coarse N a D H d (right vs)

theorem decide_side {d m l i : ℕ}
    (hl : l ≤ m) (hi : H < (m+1)*D → i ≤ a)
    (hw : k+(d+1+1)*a+1 ≤ A ∨ (m+1)*D ≤ H)
    (ht : span k i ≤ D) (hp : A^p ≤ H) :
    (k+i+(d+1)*a+1 ≤ A ∨ (l+1)*D ≤ H) ∧ volume m p (span k i) ≤ H := by
  rcases le_or_gt ((m+1)*D) H with hs | hs
  · exact ⟨Or.inr ((Nat.mul_le_mul_right _ (Nat.succ_le_succ hl)).trans hs),
      (min_le_right _ _).trans ((Nat.mul_le_mul_left _ ht).trans hs)⟩
  · obtain ⟨he,_,hf,_⟩ := widths (hi hs) (hi hs) (hw.resolve_right (not_le.mpr hs))
    exact ⟨Or.inl he,(min_le_left _ _).trans ((Nat.pow_le_pow_left hf _).trans hp)⟩

set_option maxHeartbeats 1200000 in
theorem coarse_load (d : ℕ) (vs : List (Fin n)) (hn : vs.Nodup)
    (hr : bounded (Sparse.host N) r d vs) (hk : k+(d+1)*r+1 ≤ D)
    (hc : Coarse N a D H d vs) (ha : k+(d+1)*a+1 ≤ A ∨ (vs.length+1)*D ≤ H)
    (hh : 1 ≤ H) (hp : A^p ≤ H) :
    load N p d vs k + 5*H ≤ (2*d*vs.length+6*2^d)*H := by
  induction d generalizing vs k with
  | zero => simp only [load,mul_zero,zero_mul,zero_add,pow_zero,mul_one]; omega
  | succ d ih =>
    obtain ⟨hi,hj,hl,ht⟩ := Sparse.split_bounds hr
    obtain ⟨hx,hy,h₁,h₂⟩ := widths hi hj hk
    have hjn : (left vs).length+(right vs).length = vs.length := by rw [← List.length_append,join]
    obtain ⟨h0,hu,hv⟩ := hc
    obtain ⟨hs,hx'⟩ := decide_side (show (left vs).length ≤ vs.length by omega)
      (fun h => (h0 h).1) ha h₁ hp
    obtain ⟨ht',hy'⟩ := decide_side (show (right vs).length ≤ vs.length by omega)
      (fun h => (h0 h).2) ha h₂ hp
    have hL := ih (vs := left vs) (k := _) (shores hn).1 hl hx hu hs
    have hR := ih (vs := right vs) (k := _) (shores hn).2.1 ht hy hv ht'
    have he := load_step hh hL hR hx' hy'
    rw [hjn] at he
    rw [load]
    simpa only [sizes vs hn,rank] using he

end DyadicRank.StoredCut
