import Init.Omega

theorem protectedWing (coreDegree codegree residualDegree loneDegree : Nat)
    (loss : residualDegree + 1 + codegree ≤ 12)
    (loneCap : loneDegree + coreDegree ≤ 12)
    (minBoth : 12 ≤ residualDegree + loneDegree) :
    coreDegree + codegree ≤ 11 := by omega

theorem tightWing (coreDegree codegree residualDegree loneDegree red blue : Nat)
    (loss : residualDegree + 1 + codegree ≤ 12)
    (loneCap : loneDegree + coreDegree ≤ 12)
    (tight : coreDegree + codegree = 11)
    (redMin : 6 ≤ red + loneDegree)
    (blueMin : 6 ≤ blue + loneDegree)
    (partition : red + blue + loneDegree = residualDegree) :
    residualDegree + 1 + codegree = 12 ∧ loneDegree + coreDegree = 12 ∧
    red + loneDegree = 6 ∧ blue + loneDegree = 6 := by omega

#print axioms protectedWing
#print axioms tightWing
