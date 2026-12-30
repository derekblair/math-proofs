import JumpStarTests
import JumpStarTranscript

/-! # The same ordered queries for counting and decision

For at least two colours the caller can reuse every question.
The two procedures differ in what the oracle returns.
-/

namespace JumpStar.Matrix
open HasseTreedepth Param HasseStarForest.CliqueNetwork
open HasseJump.AnchorOrder (Batch PrimeQuery divFour fours selected selected_spec
  selected_le_ceiling ceiling)

variable (g : GraphCode) {k : ℕ} (hk : 2 ≤ k)

include hk in
theorem tests_jobs : (tests (g,k)).map Subtype.val = jobs (k,g) := by
  erw [tests,dite_eq_left hk,Batch.primeList_val,jobs,ite_eq_right (Nat.not_lt.mpr hk),packet_eq g hk]

theorem test_bounds {q : PrimeQuery} (m : q ∈ tests (g,k)) :
    let p := q.val.1
    let D := primeBound (net g hk)
    D < p ∧ p ≤ ceiling k D ∧ divFour.param q = 2*(k^2+1) ∧
      fours.size q.val.2 < 2*((k^2+2)*p) := by
  rw [tests,dite_eq_left hk] at m
  have param := Batch.primeList_param m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  let t := net g hk
  let p := selected k (primeBound t) i
  have lo : primeBound t < p := (selected_spec k (primeBound_pos t)).2.2.1 i
  refine ⟨lo,selected_le_ceiling (primeBound_pos t) i,
    param.trans (congrArg (2 * ·) (anchors g hk)),?_⟩
  have size := oracleSize_lt t (carry_pos g hk) (lt_of_primeBound_lt t lo).2.1
  change ((family t).lifted (numbering g hk) p (shift t)).val.1.code.N < 2*((k^2+2)*p)
  rw [JumpStar.query_size]
  rw [show 1+2*t.m+k = k^2+1 from anchors g hk] at size
  exact Nat.mul_lt_mul_of_pos_left size (by decide)

#check tests_jobs
#check test_bounds
#print axioms tests_jobs
#print axioms test_bounds

end JumpStar.Matrix
