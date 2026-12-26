# Nine flips at half-distance 160: orienting the 16 three-cuts

This is a conditional exact reduction in the balanced nine-variable nonlinearity problem of Lou–Xu–Wang (arXiv:2610.17897v2, Open Problem 1). It is not a solution or a change to the global cap. It applies only when the nine original correction positions have no affine four-circuit, using the rank-eight reduction in RANK-EIGHT-D160-NINE-FLIP-DOUBLE-PAIR-CUTS.md. That reduction leaves the common count-four chart at centered weight 78. Among its 27 exact projected plane representatives, 17 now have no rank-eight no-circuit completion even in a relaxed model. The other ten have 97 possible projected completions between them, down from 9,508,003.

## Exact geometry

Normalize the four known projected corrections to the plane with offsets 0, 1, 2, 3 inside its direction space W. Their *original* last-coordinate parities sum to 1, since their original sum is the projection pivot, not zero. The other five projected corrections are a basis modulo W. For a projected difference d write its quotient part as the sum of a subset S of the five, and define its residual W offset by subtracting (over F2, adding) the chosen full projected basis representatives. An ambient direction of size 12 must be either a correction pair difference, or the sum of the four corrections from its selected chart. Thus it must be one of the two- or four-subset sums, with the correct lift. The exact nonzero projected possibilities are:

- Quotient weight 0, nonzero offset: the two plane pairs realizing the same offset have opposite lifts.
- Weight 1: one outside site plus one plane point gives one lift; the same outside site plus the complementary three plane points gives the opposite lift.
- Weight 2, zero residual: only the two outside sites can give it; one lift. At a nonzero residual, only those two outside sites and a pair from the plane can give it, and the two plane pairs give both lifts.
- Weight 3: only the three outside sites plus the uniquely specified plane point can give it; one lift.
- Weight 4: only the four outside sites can give it, and only at residual zero; one lift.
- Weight 5: no lift.

This yields 19 projected directions with no size-12 lift, 55 with just one and 53 with both, out of 127 nonzero projected directions. The checker directly enumerates all 256 assignments of last bits having odd plane parity, and both subset sizes, to verify the table. Its decision for a uniquely realizable lift is a linear equation on the four- or two-subset mask.

## The three-cut determines the lift

For each of the 16 directions d in which the number a of local spectral positions on the negative side is 3 or 9, write b for the negative side count out of the other 19 positions. The two ambient negative-side counts are a+b and a+19-b. Requiring both smaller sides to be at least 12 forces b to be 9 or 10. Exactly one of the lifts can then have size 12. Label the directions by last coordinate 0 for a+b and 1 for a+19-b. Direct substitution gives the only possible size-12 lift index as (b mod 2) XOR [a=3].

Let H be the xor of all opposite spectral positions. Then b mod 2 equals d·H. If the unique admissible lift is the sum of a correction subset I, its index is the xor of the last bits t_i of those corrections. Write P_i for their projected positions. Because their sum is d, fold the same H into all nine bits via u_i=t_i XOR (P_i·H). The required equation becomes XOR_{i in I} u_i = [a=3]. The sum of the four plane bits remains 1, since the projected four-sum is zero. These are necessary constraints only; they do not produce a spectrum, a valid opposite support or a Boolean function.

## Replay

Run the Node checker on `w9-sidon-rank8-three-cuts-0852.log` in this directory, emitting the JSONL survivors. It re-enumerates all 83,328 unordered quotient bases and all eligible offsets, verifies the previous 9,508,003 denominator and rejects 9,507,906 by the new equations. The exact per-plane output is in the attached log. Use the Python checker on the emitted JSONL as an independent check of every retained case: it directly tests 49,664 labels by actual pair/four subset sums and confirms 194 survive. Each projected survivor therefore has just the two complementary labels; both give identical even-subset lift bits. No unrestricted chart elimination or new Lean verification is claimed.

Next: in the surviving cases, measure all allowed opposite-cut occupancies using these now fixed single-lift bits. Because the opposite support has odd cardinality, translation by H sets its xor to zero while transforming the correction bits to the folded u_i above. This permits a finite support search with all cut parities even, without an additional requirement that the opposite support contain 0. Lower- and upper-capacity checks in the ongoing opposite-mean search can use the same constraints even without fixing the physical opposite support.

## Second reduction: opposite support modulo four

After the above translation, xor(B)=0. Thus every b(d) is even. The function q(d)=b(d)/2 mod 2 is a quadratic polynomial of d: for even b, the integer b/2 has the same parity as binom(b,2), which counts the pairs of opposite points on the negative side. Each pair contributes a product of two binary linear forms in d. There is no constant term.

For each of the 97 projected completions, the two folded labels are complementary and give the same even-subset lift bits. In each of the 127 nonzero directions, enumerate all even b in [0,19], requiring both ambient smaller sides to be at least 12 and, if one is exactly 12, that particular lift to be realized by a pair or four-subset. Whenever all remaining b yield the same q(d), impose that coefficient equation in the 28-dimensional binary space of square-free degree-one and degree-two monomials. Nine of the 97 give inconsistent systems; 88 remain. The Python replay checks the identity and its elimination on 20,480 cuts from independent arbitrary normalized opposite supports first. This is still a necessary, not sufficient, test. No remaining candidate is asserted feasible.
