/- Lean verifies exact finite parameter arithmetic, not the analytic/cryptographic arguments. -/
import Init.Omega
namespace IndependentLimit

def top4 (m : Nat) : Nat := 4*(64/m) + min (64%m) 4
def call (m : Nat) : Nat := 25+top4 m
def grouped (m q : Nat) : Nat := (m+q)*1088 + (m-5)*32 + 3325
def candidate (m : Nat) : Bool := decide (call m ≤ 56)

theorem exact_word_separation_boundary (n q e : Nat) (hq : q ≤ n) (he : 2*e < q) :
    n - (q - 2*e) + 1 = n - q + 2*e + 1 := by omega

theorem exact_group_fixtures :
    call 16 = 41 ∧ grouped 16 41 = 65693 ∧
    call 9 = 54 ∧ grouped 9 56 = 74173 ∧
    call 64 = 29 ∧ grouped 64 29 = 106397 := by decide

theorem exact_grid_minimum :
    (List.range 60).all (fun j =>
      let m := j+5
      !candidate m || decide (65693 ≤ grouped m (call m) ∧
        (grouped m (call m) = 65693 → m = 16))) = true := by decide

theorem exact_grid_mandatory56 :
    (List.range 60).all (fun j =>
      let m := j+5
      !candidate m || decide (74173 ≤ grouped m 56 ∧
        (grouped m 56 = 74173 → m = 9))) = true := by decide

theorem exact_grid_minimal29 :
    (List.range 60).all (fun j => decide (call (j+5) ≤ 29 → j+5 = 64)) = true := by decide

theorem zero_helper_other_pair_arithmetic : 
    (List.range 60).all (fun j =>
      let m := j+5
      !candidate m || decide (m = 16 ∨ 58 ≤ m + call m)) = true := by decide

theorem zero_helper_costs :
    58*1088+3325=66429 ∧ 66*1088+3325=75133 ∧
    9*1088+128+3325=13245 ∧ 16*1088+352+3325=21085 := by decide

#print axioms zero_helper_other_pair_arithmetic
#print axioms zero_helper_costs
#print axioms exact_word_separation_boundary
#print axioms exact_group_fixtures
#print axioms exact_grid_minimum
#print axioms exact_grid_mandatory56
#print axioms exact_grid_minimal29
end IndependentLimit
