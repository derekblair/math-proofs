# All affine-prime lifts of K₃,₃ and Q₃: sharp bound 32

**Theorem.** For every prime (p\equiv1\pmod3), every regular voltage lift of K₃,₃ or Q₃ by the group of affine maps (x\mapsto\omega^b x+a), (a\in\mathbf F_p), (b\in\mathbf Z/3\), contains a simple cycle of length 4, 8, 16 or 32. Either primitive cube root (omega) gives the same result. For the three exceptional primes 7, 13 and 19, the exact finite scans find a cycle of length at most 16. Disconnected lifts are included. The bound 32 is attained by a connected lift in each base family.

This strengthens the neighboring generic result from almost all translations to **all translations and all admissible primes** within these two lift families. It is a reproducible computer-assisted theorem, not a Lean proof, a claim of priority, or a resolution of Erdős–Gyárfás.

## Why the certificate covers every translation

Gauge a fixed spanning tree to zero voltages. Fix the exponent of each non-tree edge. If any exponent is nonzero, conjugate all labels by an affine translation to kill the translation of the first such label: conjugation changes (a) to (a+(1-\omega^b)t). Since (1-\omega^b\ne0), exactly one (t) does this. The remaining labels lie in the stated initial linear subspace; if all exponents are zero, use the whole space.

Work symbolically over (mathbb Q[z]/(z^2+z+1)), reducing the linear state along a projected walk to its coordinates on the current subspace. A certificate node lists a dyadic closed projected walk that starts at the identity sheet and has the same formal endpoint, with no repeated formal lifted state before closing. A translation assignment either realizes an actual simple cycle, or two prefixes at equal base vertex and exponent collide under that assignment. Each such pair is included at the node; its nonzero symbolic difference cuts out the exact collision hyperplane within the current subspace. Recurse on **every** such hyperplane, retaining other equations. The subspace dimension falls at each step, so this is induction on dimension. At a node without such pairs, the witness is simple for all assignments there.

The Python checker derives base edges and redoes each affine step, verifies closure, calculates every possible prefix collision, row-reduces each child with exact rational coefficients, checks provided branches in both directions, and reuses a certificate node only at the same checked rowspace. It verifies all 81 K₃,₃ and all 243 Q₃ exponent vectors, reaching 832 and 2,031 nodes respectively.

These equalities and the induction survive specialization to any admissible prime that does not divide a recorded pivot norm. For a nonzero Eisenstein element (x+yz), its norm is (x^2-xy+y^2); inversion divides only by that norm, and invertibility is preserved at both specializations when the norm is nonzero modulo (p). The checker tracks every rational norm numerator and denominator used for a pivot. The only prime factors it sees are 2, 3, 5, 7, 13 and 19, leaving precisely 7, 13 and 19 among primes (p\equiv1\bmod3).

## Finite exceptional primes

The separate numeric scanner enumerates the translations after the affine conjugation above. Within the remaining coordinates it keeps the zero vector and the projective representatives having first nonzero entry 1; this quotient is valid since scaling all translations by a common nonzero scalar is a group automorphism. The counts are weighted back to ordinary gauge assignments: multiplicity (1) or (p) from the conjugation step, times (1) or (p-1) from scaling. It explicitly constructs the lift and verifies simple cycles. Every table row sums to ((3p)^r), with (r=4) or (5). The original, unreduced (p=7) sweeps independently agree with both corresponding triples.

| Base | Prime | First at length 4 | First at length 8 | First at length 16 | Remainder |
| --- | ---: | ---: | ---: | ---: | ---: |
| K₃,₃ | 7 | 70,981 | 104,828 | 18,672 | 0 |
| K₃,₃ | 13 | 489,859 | 1,062,926 | 760,656 | 0 |
| K₃,₃ | 19 | 1,571,641 | 3,849,752 | 5,134,608 | 0 |
| Q₃ | 7 | 1,036,481 | 1,850,452 | 1,197,168 | 0 |
| Q₃ | 13 | 13,020,701 | 29,703,178 | 47,500,320 | 0 |
| Q₃ | 19 | 60,622,241 | 151,029,904 | 390,039,912 | 0 |

## Sharpness

At (p=1{,}000{,}003), in the same edge order, use quotient exponent code 1 with translations ((0,11,121,1331)) on K₃,₃ and exponent code 36 with ((1,11,0,1331,14641)) on Q₃. Both use a nonzero pure translation and an edge with nonzero exponent, so their non-tree labels generate the full group and both covers are connected. The independent short-cycle checker exhaustively tests lengths 4, 8 and 16 using actual lifted vertices, and explicitly checks the 32-walk from each root certificate after substitution. Thus 32 cannot be lowered uniformly, even for connected lifts.

## Replay

Run the certificate verification and exact exceptional-prime checks:

```sh
python3 verify_cover.py
python3 sharp_example.py
c++ -std=c++17 -O3 -Wall -Wextra finite.cpp -o finite
for n in 6 8; do
  for p in 7 13 19; do STOP_FIRST=1 ./finite "$n" "$p" || exit; done
done
```

Optional generator replay (the certificate itself is checked over the rationals, not trusted just because it was found over the auxiliary field):

```sh
c++ -std=c++17 -O3 -Wall -Wextra stratified-cert.cpp -o stratified-cert
for n in 6 8; do
  ./stratified-cert "$n" 1009 >/dev/null 2>"regenerated-$n.txt"
  cmp "cover$n.txt" "regenerated-$n.txt" || exit
done
python3 verify_cover.py regenerated-6.txt regenerated-8.txt
```

## Related results

[Cinna Davis's subdivided-tetrahedron dossier](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/proof/) uses a Lean-checked collision-branch certificate for all abelian voltage groups on a different base. The present calculation has different bases and uses affine, generally nonabelian groups, with rational specialization and direct checks at bad characteristics. [Burkhart's odd-order Cayley graph theorem](https://arxiv.org/abs/2611.05060) concerns Cayley graphs of odd order; these covers have even order, need not be Cayley, and are bounded here by a specific cycle length. Neither comparison is a priority claim.
