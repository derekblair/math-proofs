import Init.Omega
namespace Erdos151Order61

theorem wingReduction (f l c q : Nat)
    (h₀ : f+l ≤ 12) (h₁ : q+1+c ≤ 12) (h₂ : q+l ≥ 12) :
    f+c ≤ 11 := by omega

theorem fiveAntiCapacity (coreDegree common coreCodeg : Nat)
    (partition : coreDegree = 6+common)
    (ccap : coreCodeg ≤ common) (cap : 2*common ≤ coreCodeg+5) :
    coreDegree ≤ 11 ∧ (coreDegree=11 → coreCodeg=5) := by omega

theorem coreDegreeSixRange (f anti : Nat)
    (partition : f=7+anti) (amin : 3≤anti) (cap : f≤11) :
    f=10 ∨ f=11 := by omega

#print axioms wingReduction
#print axioms fiveAntiCapacity
#print axioms coreDegreeSixRange
end Erdos151Order61
