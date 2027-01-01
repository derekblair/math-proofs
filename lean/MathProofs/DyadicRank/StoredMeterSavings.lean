import MathProofs.DyadicRank.StoredMeterIssue

/-! Compare the two uniform per-prime budgets, with the same logical
compiler, rank quota, address size, wiring and relocation allowances.
The saving is strict even before considering a rank drop. -/
noncomputable section
namespace DyadicRank.StoredMeter
open MomentLocal (quota)
open StoredStream (width readRate)
open StoredIndex (address)
open StoredDispatch (factor cutRate)
open StoredBuild (visitRate)
open StoredTrie (node)
variable {p r : ℕ}

theorem pair_cap (n e h : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    n*h*r*(r+2) ≤ quota n e r p * (3*h) := by
  have hu : n*r^2 ≤ quota n e r p :=
    (Nat.mul_le_mul (Nat.le_succ _) (MomentGrid.square_le_scale hr hp)).trans (Nat.le_add_left _ _)
  calc
    _ ≤ n*h*r*(3*r) := Nat.mul_le_mul_left _ (by omega)
    _ = n*r^2*(3*h) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hu

theorem mask_cap (n e h : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    masks n e h p r ≤ quota n e r p * visitRate h p := by
  have hd : (h+1)*r+1 ≤ (h+2)*r := by rw [Nat.succ_mul (h+1)]; omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)).trans ?_
  calc
    _ = (n+2*e)*r*(4*h*p*(h+2)) := by ring
    _ ≤ 2*quota n e r p*(4*h*p*(h+2)) :=
      Nat.mul_le_mul_right _ (StoredFast.row_room _ _ hr hp)
    _ = _ := by unfold visitRate; ring

def portion (n h p : ℕ) := 3*h*readRate n + visitRate h p*(width n+1)

theorem reserve_le (n e h : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    reserve n e h p r ≤ quota n e r p * portion n h p * (3*node (address n e)) := by
  let A := address n e
  have hx : pairFee A n ≤ readRate n*(3*node A) := by
    rw [pairFee,← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    change 2*width n+4 ≤ 2*(width n+1)*3
    omega
  have hy : maskFee A n ≤ (width n+1)*(3*node A) := by
    rw [maskFee,← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    change width n+3 ≤ (width n+1)*3
    omega
  refine (Nat.add_le_add (Nat.mul_le_mul (pair_cap n e h hr hp) hx)
    (Nat.mul_le_mul (mask_cap n e h hr hp) hy)).trans_eq ?_
  unfold portion A
  ring

theorem portion_lt (n h p b r U : ℕ) : portion n h p < factor n h p b r U := by
  have ht : 3*h < StoredPivot.rate h := by
    have hi := Nat.mul_le_mul_right h (show 3 ≤ StoredPivot.row h+2 by unfold StoredPivot.row; omega)
    unfold StoredPivot.rate StoredPivot.probe
    omega
  have hh : readRate n ≤ cutRate n b r U := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have he : 3*h*readRate n < StoredPivot.rate h * cutRate n b r U :=
    (Nat.mul_lt_mul_of_pos_right ht (by unfold readRate; omega : 0 < readRate n)).trans_le
      (Nat.mul_le_mul_left _ hh)
  unfold portion factor
  omega

theorem padded_le (n e : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    quota (n+n) (e+2*n) r p ≤ 4*quota n e r p := by
  have hu : r ≤ MomentGrid.rankScale r p :=
    (show r ≤ r^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ hr).trans
      (MomentGrid.square_le_scale hr hp)
  have hv := Nat.mul_le_mul_left n hu
  unfold quota
  rw [Nat.add_mul e,Nat.mul_assoc 2,Nat.succ_mul (n+n),Nat.add_mul n,Nat.succ_mul n]
  omega

theorem budget_lt (n e h b : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    let Q := quota n e r p
    budget n e h p b r Q < StoredPath.budget n e h p b r Q := by
  let m := n+n
  let E := e+2*n
  let d := h+1
  let A := address m E
  let Q := quota n e r p
  let F := factor m d p b r (StoredPath.rateAt n e)
  have hq : 0 < 4*Q := Nat.mul_pos (by decide)
    ((Nat.succ_pos _).trans_le (MomentLocal.quota_base n e hr hp).1)
  have hz : 0 < 3*node A := by unfold node; omega
  have hf : reserve m E d p r < 4*Q*F*(3*node A) :=
    (reserve_le m E d hr hp).trans_lt
      (Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right _ (padded_le n e hr hp)).trans_lt
        (Nat.mul_lt_mul_of_pos_left (portion_lt _ _ _ _ _ _) hq)) hz)
  have hh : 4*Q*F + reserve m E d p r < 4*Q*F*StoredPath.scale A := by
    rw [StoredPath.scale,Nat.mul_add,Nat.mul_one]
    omega
  exact Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.add_lt_add_right hh _) _) _

end DyadicRank.StoredMeter
