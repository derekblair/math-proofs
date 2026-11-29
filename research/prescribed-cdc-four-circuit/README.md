# Every four-circuit tree complement in a cyclically 4-edge-connected cubic graph

**Theorem.** Let G be a finite simple cyclically 4-edge-connected cubic
graph. Let S be the union of four vertex-disjoint prescribed circuits,
and assume T = G − E(S) is a spanning tree. The quotient G/E(S) admits
a nowhere-zero 4-flow. Consequently G has a 5-cycle double cover in
which S is a member. Decomposing each even member into simple circuits
gives a circuit double cover containing the four prescriptions separately.

This closes the four-circuit case of
[Problem 5.1 of Hoffmann–Ostenhof, Cun-Quan Zhang and Zhang Zhang](https://doi.org/10.1016/j.ejc.2019.06.006)
in the negative direction: no four-circuit counterexample can exist.
There is no size cutoff and the proof does not require a short cut
between the prescribed circuits. The arbitrary-number question remains open.

## An abstract four-label tree theorem

Every vertex of T has degree one or three; the leaves are exactly the
vertices of S. Label each leaf by its prescribed circuit. Contract each
of the four label classes to one vertex, retaining all tree edges and
their multiplicities. For every nonempty proper subset of the labels,
any cut separating those vertices from the other labels has at least four
edges: its preimage in G has no crossing edge of S and contains one
prescribed circuit on each side. In fact the argument below uses only this
four-terminal cut condition, not the actual cyclic ordering of the leaves.

Over the additive group F₂², all three distinct nonzero values must
occur at a trivalent vertex in any nowhere-zero flow. A raw coloring
of a rooted branch enforces this local constraint but does not yet
enforce flow conservation at the four marks. Normalize the incoming
stem value to 1; palette permutations are linear automorphisms. Record
the following state for each branch.
1. A 64-bit set F of all attainable sums at the first three marks.
   The fourth sum is the stem value XOR the first three. Raw coloring
   always exists, so F is nonempty.
2. For each of the 16 subsets A of marks, the minimum branch cut with
   its parent fixed outside and exactly the marks in A fixed inside.
   Count the stem edge and clip the answer at 4. This is b(A).

At a single leaf the flux is just the stem value at its mark. The
cut costs 1 if that mark is inside, 0 otherwise. At a branch vertex
with children L and R the two child colors must be 2 and 3 in either
order. Permute the child flux sets accordingly and take the union of
their two coordinatewise-XOR sumsets. The cut recurrence is exactly

    b(A) = min(4, bL(A)+bR(A), 1+bL(complement A)+bR(complement A)).

Indeed the first alternative has the branch vertex outside; the second
pays for its stem, puts the branch vertex inside, and reverses all child
sides. The arithmetic of clipping commutes with this recurrence. These
two exact operations generate every finite branch by induction. A
full flux set is absorbing for combination with any nonempty set, so
full states can be discarded forever.

## Joining the halves

Split the original tree at any edge and attach a common virtual
midpoint to its two halves. Subdivision preserves the minimum cut.
Both stems can be normalized to 1. The quotient has a valid 4-flow
exactly when the two recorded flux sets intersect: their common
profile cancels all four mark sums under XOR. For a mark subset A,
the cut separating it from its complement has clipped cost equal
to the smaller of bL(A)+bR(A) and bL(complement A)+bR(complement A),
clipped at 4, by considering the side of the midpoint. The necessary
physical robustness condition is therefore bL(A)+bR(A) ≥ 4 for
every nonempty proper A (complements are tested separately). If
either branch is full its nonempty peer always meets it.

The independent verifier checks a finite certificate of 2,871
representatives. It expands all 24 relabelings of the marks, obtaining
54,537 distinct labeled states. The fourth coordinate is reconstructed
before renaming the marks. It checks all leaf states, every relative
pairing of nonfull children, and every relative final pairing. Every
nonfull child result lies in the certified table, and each of 729,652
disjoint relative pairings fails some terminal 4-cut. One child may
be held in its representative labeling because simultaneous relabeling
preserves both operations and all tested mark cuts. Child order is
immaterial because the two color allocations are both used. The
labeled-orbit membership verifier uses base-five cut storage and does
not call the generator or trust its search order. The different
relative-pair counts of the two programs reflect different ordering
of orbits of different sizes; both enumerate every relative case.

Thus arbitrary-depth branches are covered by the finite certificate,
and no robust disjoint pair exists. The physical tree satisfies the
robustness premise, proving the flow assertion above.

## Cover and relation to prior work

The implication from the quotient 4-flow to a prescribed 5-CDC is
the published Theorem 3.1. Alternatively it is direct for this tree:
integrate the leaf-flow differences around each prescribed circuit
into a four-element palette. Use a bit for each palette element.
The demand at each leaf is the XOR of its two incident palette bits.
The demand has even weight everywhere, and its sum over the whole
tree is zero. On every edge of T, put the XOR of demands on one
shore. The linear map from palette bits to F₂² maps that edge-mask to
the given nonzero quotient flow. The zero and full even masks map to
zero, so each tree edge has exactly two palette labels. The four
coordinate subgraphs are even; together with S they cover every
edge twice. Each even coordinate subgraph of a cubic graph is a
union of disjoint simple circuits.

The 2019 general theorem (Proposition 3.3 and Theorem 1.4) reaches
three prescribed components, with a Petersen alternative that
disappears in the cyclically 4-edge-connected case.
[Li–Hao–Luo–Zhang, Theorem 1.6](https://www.sciencedirect.com/science/article/abs/pii/S0012365X25001232)
has a bound of eight on floor(ε(H)+(5/2)k); with k=4 and a tree
complement that expression is ten. This package asserts the new
four-component structural theorem as proved here, not historical
priority or a resolution with arbitrary many prescribed components.

## Replay

See replay.sh. The certificate is sharded only for transport; its exact
concatenated hash is
`92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7`.
The standalone verifier only needs the certificate, no upstream data.
The main theorem is a written reduction plus exact independent C++
certificate verification, not an end-to-end Lean proof.

The companion `AbstractFourMarks.lean` verifies two general induction
principles for arbitrary-depth binary trees and two-half assembly when
the checker predicates are satisfied. Neither Lean theorem depends on
axioms. The concrete table correctness and the graph-to-state equations
are not formalized in Lean. Run `lean AbstractFourMarks.lean` to verify
this scope separately.
