import Std.Tactic
namespace IsolatedResidual

theorem unique_contaminated_sister
    (pendants sisters dirty clean : Nat)
    (atLeastTwo : 2 ≤ sisters) (partition : sisters = dirty + clean)
    (contamination : dirty ≤ pendants) (noTwoPendants : pendants ≤ 1)
    (noThreeClean : clean ≤ 2) (notTwoAllClean : ¬ (sisters = 2 ∧ dirty = 0)) :
    pendants = 1 ∧ dirty = 1 ∧ (sisters = 2 ∨ sisters = 3) := by omega

#print axioms unique_contaminated_sister
end IsolatedResidual
