# Pressure four, disjoint pairs within the 19-hole split

This appendix concerns only profile 3, 9/10 holes at score 1,371, in which the ten holes cause pressure four on the 9-hole shore. It excludes the two-disjoint-distance-two-pairs configuration. The shared pair, triangle and tetrahedron configurations and pressure-two profiles are not addressed here. The prescribed eight-leaf-star Q9 interval stays 1,370–1,371.

The two pair-ends h,h′ of one isolated distance-two pair of holes have exactly two common neighbors u,v. Both u,v see two holes and have occupied field either 2 or 4, so their deviations from 3 are δu,δv in {−1,+1}. Every other neighbor of h or h′ sees one hole, is occupied, and has field 3 (the only odd field in profile 3). At either hole a, the signed sum and weighted signed sum toward neighbors are both zero. Subtracting three times the first from the second therefore gives

    σ(a,u) δu + σ(a,v) δv = 0,

where σ is the edge-signing switched by the retained signs and any arbitrary hole gauge. This forces σ(a,u) σ(a,v) = −δu δv. Applying it to both holes forces sign product +1 around the square h,u,h′,v. But the signed Q8 adjacency is fully frustrated, so every square has sign product −1, invariant under switching. Contradiction.

For independent computational checks the first same-shore pair is normalized to the odd masks 1,2. The 12 classes of second pairs are exactly the 12 orbits of the even masks relative to {0,3} used in the preceding 12/15 appendix, then translated by xor 1. The orbit key comprises the sorted pair-bit column multisets on the first two and the remaining six axes, minimized over swapping the pair entries and translating by 3. Permutations within each axis block and those operations give precisely the stated orbits. All remaining holes must be distance-two isolated. Both q fields of the normalized model are checked on their correct shores: q≤1 on the 10-hole shore, and on the 9-hole shore exactly the four pair midpoints have q=2, all others q≤1.

The portable generator adds the exact nonnegative field types and local signed-neighbor count constraints, and the forward and inverse modulo-four congruences derived from Af=t f and A(t f)=8f. These necessary constraints suffice for the certificates. Only invocations in the replay script are part of this appendix, not the optional exploratory flags or other geometry cases.

All 12 fresh textual LRAT traces passed both the C++ and Python positive-hint checkers. Use CADICAL=/path/to/cadical bash replay.sh with CaDiCaL 2.1.2, Python 3 with assertions enabled and a C++20 compiler. Generated DIMACS and LRAT files are omitted. CHECK_REFERENCE_HASHES=0 skips reference digest comparison only, never the proof checks.
