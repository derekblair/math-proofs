import Init
namespace MathProofs.Research.AutonomousChain
theorem aggregate_tail_cutoff (k m : Nat) (h : m + 10 ≤ 2*k) :
    3*(m+4) ≤ 2*(k+m+1) := by omega
theorem next_atom_below_third : 3 * 80 < (243 : Nat) := by decide
theorem contraction_changes_witness :
    15 ≤ 3*9 ∧ 3*9 ≤ 2*15 ∧ 2*35 < 3*25 := by decide
#print axioms aggregate_tail_cutoff
#print axioms next_atom_below_third
#print axioms contraction_changes_witness
end MathProofs.Research.AutonomousChain
