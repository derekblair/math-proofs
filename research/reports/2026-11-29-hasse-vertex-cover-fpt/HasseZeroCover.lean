import HasseOutsideClock
import HasseEmptyOrder

/-! All n² table queries fail on an empty core. Sum their address costs
and the reads of the untouched zero tally in descending label order. -/
namespace HasseCounting.Stack.Cover
open HasseVertexCoverFPT Odometer
set_option maxHeartbeats 1300000

private theorem no_comparison (I : Input) (h : (Exec.core I).length = 0) (i j : ℕ) :
    tableAt I i j = false := by
  have empty : chosen I = ∅ := by
    rw [(Exec.core_perm I).length_eq, Finset.length_toList] at h
    exact Finset.card_eq_zero.mp h
  unfold tableAt
  split
  · rename_i ok
    apply Bool.eq_false_iff.mpr
    intro yes
    have lt : (⟨⟨i, ok.1⟩⟩ : Vertex I) < ⟨⟨j, ok.2⟩⟩ := yes
    obtain ⟨_, edge, _⟩ := exists_covBy_le_of_lt lt
    have hit := chosen_cover I edge
    simp [empty] at hit
  · rfl

private theorem untouched (I : Input) (h : (Exec.core I).length = 0) :
    counts I = List.replicate I.n 0 := by
  have stay (xs : List (ℕ × ℕ)) (cs : List ℕ) : xs.foldl (scanPair I) cs = cs := by
    induction xs generalizing cs with
    | nil => rfl
    | cons p xs ih =>
      rw [List.foldl_cons, ih]
      simp [scanPair, isEdge, no_comparison I h]
  exact stay _ _

private def descending (n : ℕ) := ∑ k ∈ Finset.range n, (n-k-1)

private theorem twice_down (n : ℕ) : 2*descending n + n = n*n := by
  induction n with
  | zero => simp [descending]
  | succ n ih =>
    have next : descending (n+1) = descending n + n := by
      unfold descending
      rw [Finset.sum_range_succ']
      simp only [show ∀ k, n+1-(k+1)-1 = n-k-1 by intro k; omega,
        Nat.sub_zero, Nat.add_sub_cancel]
    rw [next]
    nlinarith

private theorem zero_row (I : Input) (h : (Exec.core I).length = 0) (i : ℕ) (cs : List ℕ) :
    rowTicks I i cs + 1 =
      I.n*(5*I.n+5)*i + (2*I.n+4+I.n*11+5*descending I.n) := by
  have pair (j : ℕ) (l : List ℕ) :
      pairTicks I l i j + 1 = (5*I.n+5)*i + 11 + 5*j := by
    simp only [pairTicks, no_comparison I h, Bool.false_eq_true, ite_false, askTicks, queryTicks]
    ring
  simp only [rowTicks, pair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, ← Finset.mul_sum, descending]
  ring

private theorem zero_scan (I : Input) (h : (Exec.core I).length = 0) :
    scanTicks I = 2*I.n+3 + (I.n*(5*I.n+5)*descending I.n +
      I.n*(2*I.n+4+I.n*11+5*descending I.n)) := by
  simp only [scanTicks, zero_row I h, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul, ← Finset.mul_sum, descending]
  ring

private theorem zero_list (I : Input) (cs : List ℕ) (z : cs.sum = 0) :
    listTicks I cs = 2*I.n+3 + (10*descending I.n + I.n*9) := by
  have step (v : ℕ) : listStepTicks cs v + 1 = 10*v + 9 := by
    have pref := (List.take_sublist v cs).sum_le_sum (fun _ _ => Nat.zero_le _)
    have atv : cs.getD v 0 = 0 := by
      rcases Nat.lt_or_ge v cs.length with hv | hv
      · rw [List.getD_eq_getElem _ _ hv]
        exact Nat.eq_zero_of_le_zero ((List.le_sum_of_mem (List.getElem_mem hv)).trans_eq z)
      · exact List.getD_eq_default _ _ hv
    rw [listStepTicks, nthTicks, seekTicks, atv, ite_eq_left rfl]
    omega
  simp only [listTicks, step, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul, ← Finset.mul_sum, descending]
  ring

theorem zero_cover (I : Input) (h : (Exec.core I).length = 0) :
    let n := I.n
    2 * coverTicks I = 5*n^4 + 5*n^3 + 26*n^2 + 38*n + 24 := by
  have z : (counts I).sum = 0 := by
    rw [untouched I h, List.sum_replicate, smul_eq_mul, Nat.mul_zero]
  dsimp only
  rw [coverTicks, zero_scan I h, zero_list I _ z, z, initCost]
  let a := 5*I.n^2+10*I.n+10
  have cancel {x y : ℕ} (e : x + a*I.n = y + a*I.n) : x = y := Nat.add_right_cancel e
  apply cancel
  calc
    _ = a*(2*descending I.n+I.n) + (26*I.n^2+48*I.n+24) := by unfold a; ring
    _ = _ := by rw [twice_down]; unfold a; ring

end HasseCounting.Stack.Cover
