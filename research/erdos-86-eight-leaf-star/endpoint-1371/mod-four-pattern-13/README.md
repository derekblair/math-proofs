# Modulo-four compatibility and four 13/14 subcases at 1,371

This checks a necessary modulo-four condition for the prescribed-star Q9 search and excludes four subcases within the formerly unresolved 13/14 pattern 13. **Pattern 13 as a whole remains open**; the prescribed-star interval remains 1,370–1,371.

## Arithmetic verification

Let A be the canonical signed Q8 adjacency; U is the occupied-site indicator, b encodes negative retained spins and vanishes at holes, f = U - 2b, and t is the signed retained field (0 at a hole). Every signing in the extremal zero-hole-field normal form has A f = diag(t) f. Consequently

    (A - diag(t)) b = (A U - t)/2.

Both A U and t have parity q, the number of adjacent holes. Reduce the equation modulo two. The left side is the XOR of the eight neighbor bits b_y and (q mod 2)b_x. If n counts negative canonical edges to occupied neighbors, A U = 8 - q - 2n, whose second bit is q0 XOR q1 XOR (n mod 2). Since the low bits of A U and t agree, the right side is that second bit XOR the second bit of t. Fields 2 and 3 have that second bit set; holes and exceptional fields 1 and 4 do not. Anchor bits are legitimate: the spin at 0 can be +1, its canonical edges are positive, and its carried edge signs fix the adjacent spins.

The optional direct-count mode also emits the redundant inverse congruence. Multiplying A f = diag(t) f by A gives A diag(t) f = 8f, so XOR over neighbors of (q_y mod 2)b_y equals (A t)_x/2 modulo two. The sum A t is even by its exact identity, and its second bit is computed by adding the low-bit carry to the XOR of second bits (flipped at canonical negative edges with an odd field). This mode also directly counts the odd field positions on each shore. These are consequences, not additional assumptions.

The isolated Node control reconstructs the [published 1,370 witness data](../../witness-1370/README.md). It confirms rank 224, and among 1,080 parity- and moment-preserving single-label swaps, 518 pass the existing local two-moment checks and 450 of those fail modulo four. The standalone explicit XOR contradiction is checked independently of the elimination trace. An independent Python elimination uses the same fixed matrix just once and reproduces the four counts; a separate loop checks the bit formula for every possible neighbor count/negative-count pair and parity-compatible field.

## Pattern 13 subcases

In the 13/14 profile, α=4 on the 13-hole shore and the opposite shore has two field-4 sites. Pattern 13 has four hole neighbors and four positive field-2 neighbors at the exceptional vertex 0. Normalize its hole directions to 1,2,4,8. S4 permutes the first four directions without changing any anchor, so we may normalize the number m of additional holes in the same four-dimensional subcube: the chosen interior triples are the first m of 7,11,13,14. No symmetry of the full signing is assumed.

For m=4 those eight holes exhaust pressure 16, exceeding the required 12. For m=3 they already consume pressure 12. Vertices 3,5,9 each have four hole neighbors and cannot have any more: every other potential hole at one of their neighbors would immediately raise pressure, as can be checked from the four-cube masks. Consequently those three sites are retained normal field-2 vertices with at most four occupied neighbors each, so each needs a positive net signed contribution from at least one of the opposite field-4 sites by the local field equations. Each pair of 3,5,9 has only hole common neighbors. Two field-4 sites cannot therefore service all three vertices. An independent exact geometric audit of these counts is included.

When m=2, site 3 has the four prescribed neighbors 1,2,7,11 among the holes and is retained. If it has exactly four hole neighbors, it is a normal field-2 site whose signed field equation forces a field-4 neighbor among its four exterior neighbors. The exterior S4 group puts one such site at 19. If site 3 has more than four hole neighbors, at least one exterior neighbor is a hole; the same S4 normalizes one to 19. The exhaustive split is therefore q(3)=4 with a field-4 site at 19 or an exterior hole at 19. The CNF excludes each branch.

The CNF adds the modulo-four switch equations to the [earlier normal-form geometric constraints](../holes-12-15/README.md) and regenerates CaDiCaL 2.1.2 textual positive-hint LRAT traces for all four branches, independently checked. The elementary contradictions above also suffice for m=3 and m=4. No claim is made that the modulo-four equations are necessary for UNSAT or improve runtime. m=0,1 and the rest of the unresolved 13/14 cases are not covered. No end-to-end Lean or unrestricted Erdős #86 claim is made.

Run CADICAL=/path/to/cadical bash replay.sh. If another CaDiCaL build produces valid but differently ordered proofs, CHECK_REFERENCE_HASHES=0 skips only the reference hash comparison; every LRAT proof still must pass the checker.
