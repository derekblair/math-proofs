import Std

theorem ten_cherry_witness_accounting
    (junctions shafts protectedSites gaps unprotectedSites internal physical : Nat)
    (j : junctions ≤ 18) (s : shafts ≤ 17) (p : protectedSites ≤ 200)
    (g : gaps ≤ shafts+protectedSites) (u : unprotectedSites ≤ 63*gaps)
    (i : internal ≤ junctions+protectedSites+unprotectedSites)
    (h : physical = 2*internal+2) : physical ≤ 27780 := by
  omega

#print axioms ten_cherry_witness_accounting
