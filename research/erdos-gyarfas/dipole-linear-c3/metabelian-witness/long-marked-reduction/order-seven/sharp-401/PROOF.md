# Sharp odd-fiber Heawood example

There is a 5,614-vertex connected cubic metabelian bipartite dipole Schreier graph with outer marking Z²/⟨(7,0),(2,1)⟩, odd cyclic fiber of order 401, and shortest power-of-two cycle exactly 32. This is an independent finite concrete witness for sharpness of the Heawood-quotient upper bound; no minimum-order claim.

Take both shores to be copies of (Z/7) × (Z/401). On left-to-right color c let the residue increment be 0,1,5 respectively and add the offset listed at the starting left residue:
```
color 0:   (0,0,0,0,0,0,0)
color 1:   (0,0,0,0,0,0,355)
color 2:   (208,331,0,173,44,168,295).
```
All arithmetic on fibers is modulo 401. Directions are inverted on right-to-left steps. Distinct colors have distinct projected neighbors. The two nontrivial bijections on a single shore are x,y. Their generated group lies in the split extension of the abelian group of residue-indexed additive offsets by Z/7, so it is metabelian. Its projection is onto Z/7. The color hexagon 012012 spells x⁻¹ y x y⁻¹, a commutator acting as translation within each residue; its seven translations are (133,278,285,228,129,277,274). Since 401 is prime, each is a generator of the respective fiber. Consequently G' has exactly the residue fibers as its orbits, the G-action is transitive, and the stabilizer H of (0,0) gives the desired Schreier action. The marked outer quotient G/(HG') is exactly Z/7 with marks 1 and 5, hence relation lattice ⟨(7,0),(2,1)⟩.

Any simple cycle lifts from a cyclically nonbacktracking trace of the same edge count on the base: consecutive colors including wrap-around are distinct. A closed lifted trace must have zero sum of its directed voltages. The standalone Python checker enumerates all such base traces from each left residue, with modular offsets. There are 0, 168 and 64,008 base traces at lengths 4, 8 and 16 respectively, and none has zero voltage. The literal 32-word `02101020120101012012101021020121` from left residue 0 and fiber value 0 gives a simple C32 by checking every vertex. These are exact checks, not Monte Carlo or an unverified enumeration bound.

Run `python3 verify.py`; this uses only Python 3's standard library. The written group argument above identifies the problem's marked quotient without assuming that the prime-fiber graph is vertex-transitive. No priority claim.
