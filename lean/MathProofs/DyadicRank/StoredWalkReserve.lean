import MathProofs.DyadicRank.StoredWalkTraffic

/-! Fit the additional arrays as well as the trace in the numerical
ledger. F bounds the number of partition words and H is the height.
The prime table, immutable input and fixed pattern are separate. -/
namespace DyadicRank.StoredWalk
variable {n : Nat}

def room (p : Nat) (N : Graph n) (ws : List (List Nat)) :=
  need p N ws + (4*n + 3*raw N + 1) +
    (3*n + 2*arcs N + p + walks N + 2*ws.length) + ((p+2)*n + 2)

theorem room_le (p : Nat) (N : Graph n) (ws : List (List Nat)) {F Q : Nat}
    (hf : 1 ≤ F) (hl : ws.length ≤ F) (hn : n+1 ≤ Q) (he : raw N ≤ Q)
    (hw : walks N ≤ Q) :
    room p N ws ≤ 10 + 2*((p+2)*n) + 40*(F*(Q*(p+1))) := by
  have hq : 1 ≤ Q := by omega
  have h₁ : Q ≤ Q*(p+1) := Nat.le_mul_of_pos_right _ (by omega)
  have h₂ : p+1 ≤ Q*(p+1) := Nat.le_mul_of_pos_left _ hq
  have h₃ : Q*(p+1) ≤ F*(Q*(p+1)) := Nat.le_mul_of_pos_left _ hf
  have h₄ : F ≤ F*(Q*(p+1)) := Nat.le_mul_of_pos_right _ (by omega)
  have h₅ : (p+2)*n ≤ 2*(Q*(p+1)) := by
    rw [Nat.mul_comm (p+2), Nat.mul_left_comm 2]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₆ : 1+(3*p+2)*walks N ≤ 3*(Q*(p+1)) := by
    have := Nat.mul_le_mul_left (3*p+2) hw
    rw [Nat.mul_comm (3*p+2) Q, Nat.mul_add Q, Nat.mul_left_comm Q 3, Nat.mul_comm Q 2] at this
    rw [Nat.mul_succ]
    omega
  have h₇ : 6*ws.length*(1+(3*p+2)*walks N) ≤ 18*(F*(Q*(p+1))) := by
    rw [Nat.mul_assoc]
    have h := Nat.mul_le_mul hl h₆
    rw [Nat.mul_left_comm F 3] at h
    omega
  have := need_le p N ws
  have := arcs_le N
  unfold room
  omega

theorem ledger_fit (p : Nat) (N : Graph n) (ws : List (List Nat)) {F Q H : Nat}
    (hf : 1 ≤ F) (hl : ws.length ≤ F) (hn : n+1 ≤ Q) (he : raw N ≤ Q)
    (hw : walks N ≤ Q) (hh : 1 ≤ H) :
    room p N ws ≤ 2308 + 2*((p+2)*n) + F*(Q*(10^7*(p+1)*H^(p+2))) := by
  refine Nat.le_trans (room_le p N ws hf hl hn he hw) (Nat.add_le_add (by omega) ?_)
  rw [Nat.mul_left_comm 40 F, Nat.mul_left_comm 40 Q]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.mul_le_mul_right (p+1) (show 40 ≤ 10^7 by decide))
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hh))

theorem universal_fit (p : Nat) (N : Graph n) (ws : List (List Nat)) {F H : Nat}
    (hf : 1 ≤ F) (hl : ws.length ≤ F) (hh : 1 ≤ H) :
    room p N ws ≤ 2308 + 2*((p+2)*n) +
      F*((raw N*(n+1)+(n+1)*(n+1)^p)*(10^7*(p+1)*H^(p+2))) := by
  have h : n+1 ≤ (n+1)*(n+1)^p := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have h' := walks_le N
  rw [Nat.mul_comm n] at h'
  apply ledger_fit p N ws hf hl _ _ _ hh <;> rw [Nat.mul_succ (raw N)] <;> omega

end DyadicRank.StoredWalk
