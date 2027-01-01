import JumpStarDecision
import JumpStarDivisor

/-! # A nonadaptive list of prime divisibility questions for Clique -/

namespace JumpStar.Matrix
open HasseTreedepth Param HasseStarForest PartiteClique
open HasseJump.AnchorOrder (Batch PrimeQuery divFour emptyTest emptyTest_no emptyTest_param)

noncomputable def tests (x : GraphCode × ℕ) : List PrimeQuery :=
  if hk : 2 ≤ x.2 then
    Batch.primeList (packetFor (net x.1 hk) (numbering x.1 hk))
      (primeBound_pos (net x.1 hk))
  else if 0 < small (x.2,x.1) then [emptyTest] else []

theorem tests_correct (x : GraphCode × ℕ) :
    clique.Yes x ↔ combineAnyFalse ((tests x).map divFour.answer) = true := by
  erw [combineAnyFalse_map_answer (Q := divFour)]
  obtain ⟨g,k⟩ := x
  erw [← answer_pos]
  by_cases h : 2 ≤ k
  · have pos : 0 < answer (k,g) ↔ 0 < mcliqueCount (copies g k) := by
      rw [ordered]
      change 0 < kcliqueCount g.graph k ↔ 0 < k.factorial * kcliqueCount g.graph k
      constructor
      · exact Nat.mul_pos (Nat.factorial_pos _)
      · intro hp
        exact Nat.pos_of_ne_zero fun hz => hp.ne' (by rw [hz,mul_zero])
    rw [tests,dite_eq_left h]
    exact pos.trans (detect (net g h) (numbering g h) (by omega) (carry_pos g h))
  · rw [tests,dite_eq_right h]
    have eq : answer (k,g) = small (k,g) := (small_eq g (by omega : k < 2)).symm
    rw [eq]
    by_cases p : 0 < small (k,g)
    · rw [ite_eq_left p]
      exact ⟨fun _ => ⟨_,List.mem_singleton.mpr rfl,emptyTest_no⟩,fun _ => p⟩
    · rw [ite_eq_right p]
      simp [p]
      intro x hx
      cases hx

theorem tests_length (g : GraphCode) {k : ℕ} (h : 2 ≤ k) :
    (tests (g,k)).length = k := by
  erw [tests,dite_eq_left h,Batch.primeList_length]; rfl

theorem tests_short (x : GraphCode × ℕ) : (tests x).length ≤ x.2+1 := by
  unfold tests
  split_ifs
  · erw [Batch.primeList_length]
    exact Nat.le_succ _
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · exact Nat.zero_le _

theorem tests_param (x : GraphCode × ℕ) (q : PrimeQuery) (hq : q ∈ tests x) :
    divFour.param q ≤ 2*(x.2^2+1) := by
  unfold tests at hq
  split_ifs at hq with hk
  · rw [Batch.primeList_param hq]
    exact (congrArg (2 * ·) (anchors x.1 hk)).le
  · rw [List.mem_singleton] at hq
    subst q
    rw [emptyTest_param]
    exact Nat.zero_le _
  · exact (List.not_mem_nil hq).elim

/-- The dependent construction above is emitted by the matrix algorithm.
The comparison and both branches are charged on every input. -/
theorem pts_tests {M : CostModel} : PTS M tests := by
  have swap : PTS M fun x : GraphCode × ℕ => (x.2,x.1) := PTS.snd.pair PTS.fst
  have base : PTS M fun x : GraphCode × ℕ =>
      if 0 < small (x.2,x.1) then [emptyTest.val] else [] :=
    PTS.ite (PTS.lt (PTS.const 0) (swap.comp pts_small)) (PTS.const _) (PTS.const _)
  have raw : PTS M fun x : GraphCode × ℕ =>
      if 2 ≤ x.2 then Batch.requests (packet (x.2,x.1))
      else if 0 < small (x.2,x.1) then [emptyTest.val] else [] :=
    PTS.ite (PTS.le (PTS.const 2) PTS.snd) ((swap.comp pts_packet).comp Batch.pts_requests) base
  refine raw.recode fun x => ?_
  by_cases hk : 2 ≤ x.2
  · rw [tests,dite_eq_left hk,ite_eq_left hk,packet_eq x.1 hk]
    exact Batch.primeList_code _ _
  · rw [tests,dite_eq_right hk,ite_eq_right hk]
    split_ifs <;> rfl

#check tests_correct
#check pts_tests
#print axioms tests
#print axioms tests_correct
#print axioms tests_length
#print axioms tests_short
#print axioms tests_param
#print axioms pts_tests

end JumpStar.Matrix
