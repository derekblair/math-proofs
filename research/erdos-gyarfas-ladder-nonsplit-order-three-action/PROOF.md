# A nonsplit order-three-action range for regular ladder covers

Let G be finite, with odd abelian derived subgroup A, and cyclic conjugation image of order dividing three on A. Then a finite regular G-cover of the four-cell ladder has a simple dyadic cycle in either of the following cases:

1. The action is trivial on all p-primary parts of A for p≠3 (the nilpotent case).
2. For some p≠3 the moving part of A_p is nonzero and either p is not in {7,13,19}, or that moving part has exponent at least p².

In particular the remaining group-theoretic range is that the nontrivial prime-to-three moving parts are all elementary abelian at the three listed primes. An entire component of a restricted prism or larger graph cover may be treated this way whenever its deck satisfies the stated condition. There is no group-splitting requirement.

## Quotient and normalized pair

Use the [nonsplit tetrahedron reduction](../erdos-gyarfas-k4-nonsplit-order-three-action/PROOF.md). If all prime-to-three parts are fixed the deck is nilpotent, so use the [finite nilpotent ladder theorem](../erdos-gyarfas-all-finite-nilpotent-ladder-covers/PROOF.md). Otherwise, at a prime p as in case 2, average the order-three action to isolate the moving part. If p is not exceptional, take a simple Eisenstein module field quotient; its deck marker is F⋊C3.

If p is exceptional, then p≡1 mod 3. On the moving p-primary part the polynomial z²+z+1 annihilates the action and its two roots lift distinctly over Z/p^h (where p^h is the exponent of the module), since their derivatives are units. The two coprime linear factors give the direct sum of their kernels. A component with exponent at least p² has a cyclic quotient Z/p² carrying that root as scalar, by the structure theorem for finite abelian p-groups; every subgroup in this component is invariant under the scalar. Use this cyclic ring R instead of F as the moving quotient. In both cases, on the selected ring the nontrivial action has order three and 1−ρ is invertible.

After factoring the derived group to the chosen ring the extension splits: each coset of the ring has a unique representative centralizing a lift of the nontrivial rotation, by invertibility of 1−ρ. Factor the central kernel of the complement action to get the affine marker R⋊C3. Because ρ is nontrivial there, the angular image of the marker detects the entire action on A.

Choose normalized ladder gains whose images do not commute after reduction mod p in that marker. Such a pair exists since the projected gains generate the nonabelian mod-p marker. Its literal two-chord base is the adjacent-square theta or one of the two square barbells. At least one of its rotations is nontrivial. By conjugating in the marker make the first chosen rotating gain have translation zero, and scale so the other has translation one; it is a unit since the pair does not commute mod p. Choose the primitive root or its inverse to express the first chosen rotation as ω, and let the other angle be t. This is one of the checked normalized cases in each of the three local bases.

## Translated dyadic barbells

The replay gives two disjoint translates of the same projected cycle of dyadic length D and a bridge of length D with interior disjoint from both, in each normalized case. Different angular phases are distinct; for equal angles and equal target site, all distinct phases have nonzero integral Eisenstein norm at most 28 and with prime factors in {2,3,7,13,19}. Thus reduction to a field of a nonexceptional characteristic preserves the entire chart. For the ring Z/p² at an exceptional prime, a collision would imply p² divisibility of the integral norm, impossible since p²≥49. The chart again survives.

Transport the second return gain around the bridge to the first cycle’s root. The two return gains X,Y are conjugate in G (the two cycles have the same raw projected word up to cyclic shift, since one is a deck translate). They differ by an element of A; each centralizes A by its trivial angular image. Hence they commute. The barbell walk from the earlier proof applies to these two return gains: if either is trivial, lift that simple cycle of length D; if they match up to inverse, the shorter combined walk is simple of length 4D; otherwise the commutator walk is simple of length 8D. The four bridge phase sheets are distinguished by 1,X,Y,XY in the last case.

Run node verify.js charts.json to replay all 18 charts, 2,862 phases and their norm exclusions. This is independent of the chart search, and no negative claim about the excluded characteristics is made. Not formalized end to end in Lean; the unrestricted conjecture is not asserted.
