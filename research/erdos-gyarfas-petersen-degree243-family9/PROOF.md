# One complete 243-sheet Petersen-cover family

**Theorem (exact computer-assisted).** If a connected 243-sheet Petersen cover with 3-group monodromy factors through normalized first-stage representative 9, then it has a simple power-of-two cycle. Here representative 9 is the cyclic first-cover voltage (0,1,1,1,1,1), up to a relabeling of the base and choice of deck generator. The other twelve first-stage representatives are outside this packet.

Refine the subgroup chain as in [the degree-81 theorem](../erdos-gyarfas-petersen-degree81-all-three-primary/PROOF.md). There are five cyclic three-cover steps. We prove that every possible connected second-stage graph above the prescribed 30-vertex first graph contains a **doubled square with equal connector lengths**: two disjoint cycles each of length 2m, with two disjoint connector paths of length m, touching opposite positions of each cycle. The exact checker reconstructs every representative 90-vertex second graph and verifies this literal witness for m=4 or 8.

Three cyclic three-cover steps remain. The local atlas in [the ten-family result](../erdos-gyarfas-petersen-degree81-ten-families/PROOF.md) certifies all 27 local voltages over the equal-connector doubled square at scale 4, each with two further lifts. Any equal-connector chart at scale 8 uniformly doubles all six compact edge lengths. Voltage transport on each compact edge depends only on the summed transport along its subdivided path and is unchanged by this rescaling. Thus the scale-4 certificate supplies a dyadic cycle at scale 8 as well. This proves the conclusion for any choices of the last three voltages and does not require the top cover to be regular.

The method of signed graph automorphism pullbacks and orbit enumeration is the same as for degree 81. There are exactly 722,943 nonzero signed voltage orbits, independently counted by Burnside's lemma in orbit_count.py. Literal checking found 718,230 equal-connector witnesses of scale 4 and 4,713 of scale 8, with zero unmatched orbits. It also verifies that all 43,046,720 nonzero normalized second-stage tuples are assigned to a checked orbit.

```sh
bash replay-nine.sh
```

Exact replay prints:
```
range 1 43046721 reps 722943 scale4 718230 scale8 4713 holdouts 0 digest 5468862860123116503
```
This is not an end-to-end Lean theorem, nor a result about all 243-sheet covers.

## Second verified first-stage family

The identical equal-connector proof also closes representative **12**, with cyclic first-stage voltage (1,1,0,1,1,0) in the same gauge. All 602,152 nonzero signed second-stage orbits are matched: 575,741 scale-four and 26,411 scale-eight witnesses, zero exceptions. Burnside enumeration independently gives 602,152 orbits of this first graph. Run `bash replay-twelve.sh` for this separate case; the exact digest is 17646714451973671497.

The two verified degree-243 families are therefore 9 and 12. No claim is made about the other degree-243 families.
