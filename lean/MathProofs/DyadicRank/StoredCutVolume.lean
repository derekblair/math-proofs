import MathProofs.DyadicRank.StoredCutTree

/-! Separate all row charges from the cost of contracting the
rectangles. Use the actual directed ranks on the ancestor path.
The residual volume is independent of the weights and primes. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset
variable {n p k r D : ℕ} {N : Fin n → List (Fin n)}

def load (N : Fin n → List (Fin n)) (p : ℕ) : ℕ → List (Fin n) → ℕ → ℕ
  | 0, _, _ => 1
  | d+1, vs, k =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let i := rank N s t
    let j := rank N t s
    load N p d (left vs) (k+i) + load N p d (right vs) (k+j) + 3 +
      (s.card+t.card+1)*(volume (s.card+t.card) p (span k i) +
        volume (s.card+t.card) p (span k j))

theorem widths {d i j : ℕ} (hi : i ≤ r) (hj : j ≤ r)
    (hk : k+(d+1+1)*r+1 ≤ D) :
    k+i+(d+1)*r+1 ≤ D ∧ k+j+(d+1)*r+1 ≤ D ∧ span k i ≤ D ∧ span k j ≤ D := by
  unfold span
  rw [Nat.succ_mul,Nat.succ_mul] at hk
  rw [Nat.succ_mul]
  omega

theorem bills (s t : Finset (Fin n)) (c : Fin n → ℕ) (p i j : ℕ)
    (hi : i ≤ D) (hj : j ≤ D) :
    hybridCost s t c p i + hybridCost t s c p j ≤
      2*((∑ x ∈ s, c x)+(∑ y ∈ t, c y))*(p*D) +
      (s.card+t.card+1)*(volume (s.card+t.card) p i +
        volume (s.card+t.card) p j)*(4*p+10) := by
  unfold hybridCost
  rw [Nat.add_comm t.card s.card]
  refine (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left p hi)) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left p hj)) _)).trans_eq ?_
  ring

set_option maxHeartbeats 1000000 in
theorem spend_bound (c : Fin n → ℕ) (d : ℕ) (vs : List (Fin n))
    (hn : vs.Nodup) (hr : bounded (Sparse.host N) r d vs) (hk : k+(d+1)*r+1 ≤ D) :
    spend N c p d vs k ≤ 2*d*(∑ x ∈ vs.toFinset, c x)*(p*D) + load N p d vs k*(4*p+10) := by
  induction d generalizing vs k with
  | zero => simp only [spend,load,one_mul]; omega
  | succ d ih =>
    obtain ⟨hi,hj,hl,ht⟩ := Sparse.split_bounds hr
    obtain ⟨hx,hy,h₁,h₂⟩ := widths hi hj hk
    obtain ⟨hnl,hnr,hd⟩ := shores hn
    have ha := ih (vs := left vs) (k := _) hnl hl hx
    have hb := ih (vs := right vs) (k := _) hnr ht hy
    have hc := bills (left vs).toFinset (right vs).toFinset c p _ _ h₁ h₂
    simp only [spend,load,Hier.partition vs,sum_union hd,rank]
    have hu : 3 ≤ 3*(4*p+10) := by omega
    have he := Nat.add_le_add (Nat.add_le_add ha hb) (Nat.add_le_add hc hu)
    refine le_trans ?_ (le_trans he ?_) <;> apply le_of_eq <;> ring

end DyadicRank.StoredCut
