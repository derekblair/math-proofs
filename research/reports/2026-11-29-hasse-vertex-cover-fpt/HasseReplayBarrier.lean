import HasseLiveReplay

/-! Finite budgets that cannot reach halt by literal replay. The bound
comes from the actual width factor of the interpolation program and
applies even to the smallest input that reaches the relevant branch. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

private theorem scan_pairs {V : Type} [DecidableEq V] (l : List (V × V))
    (good : ∀ p ∈ l, p.1 ≠ p.2) : ∃ m, (scanEdges l).card = 2*m := by
  induction l with
  | nil => exact ⟨0, by simp [scanEdges]⟩
  | cons p l ih =>
    obtain ⟨m, size⟩ := ih (fun q h => good q (List.mem_cons_of_mem _ h))
    change ∃ m, (addPair p (scanEdges l)).card = 2*m
    by_cases hit : p.1 ∈ scanEdges l ∨ p.2 ∈ scanEdges l
    · refine ⟨m, ?_⟩
      rw [addPair, ite_eq_left hit, size]
    · have right : p.2 ∉ scanEdges l := fun h => hit (.inr h)
      have left : p.1 ∉ insert p.2 (scanEdges l) := by
        intro h
        rcases Finset.mem_insert.mp h with e | mem
        · exact good p List.mem_cons_self e
        · exact hit (.inl mem)
      refine ⟨m+1, ?_⟩
      rw [addPair, ite_eq_right hit, Finset.card_insert_of_notMem left,
        Finset.card_insert_of_notMem right, size, Nat.mul_add, Nat.mul_one, Nat.add_assoc]

/-- Each newly selected Hasse edge contributes two distinct fresh labels. -/
theorem core_pairs (I : Input) : ∃ m, (Exec.core I).length = 2*m := by
  rw [(Exec.core_perm I).length_eq, Finset.length_toList, chosen, Finset.card_map]
  apply scan_pairs (edgeList I)
  intro p hp e
  have h := ((edge_list I p).mp hp).1
  rw [e, I.irrefl] at h
  contradiction

/-- Lower bounds on the core length and the fourth power of the input
length give a power of two paid by every complete interpolation. -/
theorem callFloor_bits (I : Input) (h b : ℕ) (core : h ≤ (Exec.core I).length)
    (bits : 2^b ≤ (encodeInput I).length^4) :
    2^(8 + 96*(2*h+1)^2 + b) ≤ callFloor I := by
  have count : Reader.countFactor h ≤ Reader.countFactor (Exec.core I).length := by
    have order : 2*h+1 ≤ 2*(Exec.core I).length+1 := by omega
    unfold Reader.countFactor
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left (2^4) (Nat.pow_le_pow_left order 2))
  have scale : Reader.countFactor h ≤ Reader.scale (Exec.core I).length :=
    count.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have power : (2 : ℕ)^(96*(2*h+1)^2) = (Reader.countFactor h)^6 := by
    rw [Reader.countFactor, ← pow_mul,
      show 96*(2*h+1)^2 = 2^4*(2*h+1)^2*6 by ring]
  rw [pow_add, pow_add, power, callFloor]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left scale 6)) bits

/-- The original program interpolates even on the one-bit empty input. -/
theorem paired_barrier (I : Input) (fuel : ℕ) (budget : fuel ≤ 2^104) :
    stillRunning pairedCode I fuel = true := by
  have len : 0 < (encodeInput I).length := by rw [input_length]; omega
  have floor : 2^104 ≤ callFloor I :=
    callFloor_bits I 0 0 (Nat.zero_le _) (Nat.one_le_pow 4 _ len)
  obtain ⟨_, lo, tr⟩ := paired_floor I
  have one := Nat.le_mul_of_pos_left (callFloor I) (Loop.visits_pos I)
  exact (stillRunning_iff tr fuel).mpr (((budget.trans floor).trans one).trans_lt lo)

/-- A nonempty proper core has at least two labels, so the input has
at least three labels and thirteen bits. Its fourth power pays 14
further powers of two beyond the width contribution of 2408. -/
theorem proper_callFloor (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) : 2^2422 ≤ callFloor I := by
  obtain ⟨m, pairs⟩ := core_pairs I
  have two : 2 ≤ (Exec.core I).length := by omega
  have three : 3 ≤ I.n := by omega
  have len : 13 ≤ (encodeInput I).length := by
    rw [input_length]
    have := Nat.mul_le_mul three three
    omega
  set_option exponentiation.threshold 3000 in
  exact callFloor_bits I 2 14 two
    ((show 2^14 ≤ (13 : ℕ)^4 by decide).trans (Nat.pow_le_pow_left len 4))

/-- At any such budget both unmodified controllers still have a live
control label. Neither a proposed cut list nor a clock estimate is needed. -/
theorem proper_barrier (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) (fuel : ℕ) (budget : fuel ≤ 2^2422) :
    stillRunning pairedCode I fuel = true ∧ stillRunning adaptiveCode I fuel = true := by
  obtain ⟨t, lo, a, b⟩ := proper_traces I pos lt
  have one := Nat.le_mul_of_pos_left (callFloor I) (Loop.visits_pos I)
  have below : fuel < t := ((budget.trans (proper_callFloor I pos lt)).trans one).trans_lt lo
  exact ⟨(stillRunning_iff a fuel).mpr below,
    (stillRunning_iff b fuel).mpr (below.trans_le (Nat.le_add_right _ _))⟩

end HasseCounting.Stack.SampleSweep
