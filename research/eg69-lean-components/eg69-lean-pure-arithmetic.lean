import Std

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace EG69

/-- Arithmetic size reduction. (h,u) count cubic and deficient plus points.
The degree equalities, excess bound, and incidence inequality are premises,
not facts derived here from a Lean graph model. -/
theorem pure_core_size (p q h u : Nat)
    (hp : p ≤ 32) (hq : q ≤ 28)
    (hsum : h + u = p)
    (hdegree : 3*h + 2*u = 3*q)
    (hexcess : p + 24 ≤ 2*q)
    (hinc : h ≤ 2*u) :
    p = 32 ∧ q = 28 ∧ h = 20 ∧ u = 12 := by omega

/-- Two times the port-pair capacity when upper bounds on the maximum branch
at ordinary types 3, 0, 1, 2 are respectively 4, 6, 7, 8. The graph bound
that makes these numbers useful is not formalized here. -/
def twiceCapacity (p0 p1 p2 p3 : Nat) : Nat :=
  4 * (p3 * (p3-1)) +
  6 * (p0 * (p0-1) + 2*p0*p3) +
  7 * (p1 * (p1-1) + 2*p1*(p3+p0)) +
  8 * (p2 * (p2-1) + 2*p2*(p3+p0+p1))

def branchMass (p1 p2 p3 : Nat) : Nat := 600 - (5*p1 + 8*p2 + 9*p3)

def squareMassBound (p1 p2 p3 : Nat) : Nat :=
  3600 + 12*p3 - (30*p1 + 26*p2)

theorem seven_profiles (p0 p1 p2 p3 : Nat)
    (hlen : p0+p1+p2+p3=28) (hdef : p1+2*p2+3*p3=24) (hcub : 20≤p1+p2) :
    (p0=4 ∧ p1=24 ∧ p2=0 ∧ p3=0) ∨
    (p0=5 ∧ p1=22 ∧ p2=1 ∧ p3=0) ∨
    (p0=6 ∧ p1=20 ∧ p2=2 ∧ p3=0) ∨
    (p0=6 ∧ p1=21 ∧ p2=0 ∧ p3=1) ∨
    (p0=7 ∧ p1=18 ∧ p2=3 ∧ p3=0) ∨
    (p0=7 ∧ p1=19 ∧ p2=1 ∧ p3=1) ∨
    (p0=8 ∧ p1=16 ∧ p2=4 ∧ p3=0) := by
  have h3 : p3 = 0 ∨ p3 = 1 := by omega
  rcases h3 with rfl | rfl
  · have h2 : p2 = 0 ∨ p2 = 1 ∨ p2 = 2 ∨ p2 = 3 ∨ p2 = 4 := by omega
    rcases h2 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by omega,by omega,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,rfl,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,rfl,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,rfl,rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,rfl⟩)))))
  · have h2 : p2 = 0 ∨ p2 = 1 := by omega
    rcases h2 with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,rfl,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,rfl,rfl⟩)))))

theorem seven_profile_positive_margin (p0 p1 p2 p3 : Nat)
    (hlen : p0+p1+p2+p3=28) (hdef : p1+2*p2+3*p3=24) (hcub : 20≤p1+p2) :
    28 * squareMassBound p1 p2 p3 + 28 * twiceCapacity p0 p1 p2 p3 <
      branchMass p1 p2 p3 * branchMass p1 p2 p3 := by
  rcases seven_profiles p0 p1 p2 p3 hlen hdef hcub with
    (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
     ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
     ⟨rfl,rfl,rfl,rfl⟩) <;> decide

/-- Conditional contradiction once the graph path-counting arguments have
established the Jensen lower bound and port upper bound. -/
theorem pure_core_arithmetic_contradiction
    (p q h u p0 p1 p2 p3 paths squareMass : Nat)
    (hp : p ≤ 32) (hq : q ≤ 28)
    (hsum : h + u = p) (hdegree : 3*h + 2*u = 3*q)
    (hexcess : p + 24 ≤ 2*q) (hinc : h ≤ 2*u)
    (hlen : p0+p1+p2+p3=q) (hdef : p1+2*p2+3*p3=2*u) (hcub : h≤p1+p2)
    (hjensen : branchMass p1 p2 p3 * branchMass p1 p2 p3 ≤ q * (2 * paths + squareMass))
    (hsquares : squareMass ≤ squareMassBound p1 p2 p3)
    (hcap : 2 * paths ≤ twiceCapacity p0 p1 p2 p3) : False := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := pure_core_size p q h u hp hq hsum hdegree hexcess hinc
  have strict := seven_profile_positive_margin p0 p1 p2 p3 hlen hdef hcub
  omega

#print axioms pure_core_size
#print axioms seven_profiles
#print axioms seven_profile_positive_margin
#print axioms pure_core_arithmetic_contradiction

end EG69
