# A metadata-only privacy and contingency audit for threshold refresh forests

This is a defensive audit for custody of a wrapping key, not a new KEM and not a workflow for another party's system. It accepts only synthetic or authorized observation metadata, never shares, refresh values, secrets, users or endpoints. It extends the [additive interval audit](../pq-refresh-interval-audit/PROOF.md) from all-custodians additive sharing to arbitrary Shamir threshold on a supplied forest of allowed refresh-difference relationships.

## Model

Fix a finite field \(F\) and distinct public nonzero evaluation points. At each epoch \(v\) let
\[
f_v(X)=s+a_{v,1}X+\cdots+a_{v,k-1}X^{k-1}
\]
have independent uniform nonconstant coefficients conditional on the same secret \(s\). The transcript may reveal individual evaluations \(f_v(x)\), and differences \(f_w(x)-f_v(x)\) at the same evaluation point on specified epoch pairs. A supplied forest contains all pairs that occur; its edge with an empty point set imposes no relation. No mixtures of several points, other projections, unmodeled retained randomness, active modification, side channels or actual secure erasure are in scope. This accounts for explicitly marked observations in the [proactive sharing setting of Herzberg et al.](https://www.cs.cornell.edu/courses/cs754/2001fa/339.PDF); it is not a proof of an entire deployed refresh protocol.

Let \(d=k-1\) and \(b_x=(x,x^2,\ldots,x^d)\). For any fixed possible transcript, a secret increase of 1 is compatible exactly when there are coefficient changes \(z_v\in F^d\) with
\[
b_x z_v=-1 \text{ at each direct mark},\qquad
b_x(z_w-z_v)=0 \text{ at each difference mark on }vw .
\]
These are constraints on hypothetical translations of histories, not on the original share values. If a translation exists, multiplying it by any field element gives equal-likelihood bijections between compatible histories for all secret values, so the secret remains statistically hidden. If none exists, two compatible secrets cannot differ by a nonzero element, since scaling their difference would give a translation of 1. The result is exact for every possible listed transcript. With adaptive marks, condition on the observer's independent coins; histories having the identical observed values then make the same decisions, so the same argument applies within the model.

## Exact affine messages

At vertex \(v\), form the affine space \(H_v\) given by its direct constraints. On edge \(vw\), form the linear space \(K_{vw}\) of permitted coefficient differences. Cut that edge in the forest. A message \(S_{v\to w}\) is the set of possible \(z_v\) on the side containing \(v\). For independent branches, a value at \(v\) has an extension if and only if it extends into each branch individually, because the branch histories overlap only at \(v\). Therefore
\[
 S_{v\to w}=H_v\cap \bigcap_{u\sim v,\ u\ne w}\bigl(S_{u\to v}+K_{uv}\bigr).
\]
The plus is a Minkowski sum; the same kernel works in either direction. A root computation decides feasibility for the component; all components must pass. A second pass computes messages in the other direction, reusing prefix and suffix intersections at high-degree vertices. This never assumes all members of a high-degree star can be processed with a quadratic number of intersections. The full marginal space at a vertex is the same intersection including all neighbors.

For a supplied edge oriented \(v\to w\), compute the pair marginal exactly:
\[
 (z_v,z_w)\in S_{v\to w}\times S_{w\to v},\qquad z_w-z_v\in K_{vw}.
\]
Projection to the difference gives the complete affine difference space on that edge. There are no missing cross-branch constraints, since the sides after removing the edge are disjoint. The path special case is an ordinary forward/backward pass with successive kernel sums and local intersections.

## One additional marked record, without rerunning the audit

Given a private profile, a single additional direct mark remains safe exactly when zero can occur on the corresponding evaluation of a feasible translation polynomial at that vertex. The same holds for a single additional difference mark on a listed forest edge, using its projected difference space. This uses the *full* marginals, not a prefix-only picture. A new edge closing a forest cycle is not covered by the single-edge summary, nor does individual safety imply the joint safety of several added marks.

For either marginal, write its evaluation polynomials as \(P_0+\operatorname{span}\{P_1,\ldots,P_j\}\), with constant term 1 for direct evaluations or 0 for differences. Let \(g=\gcd(P_1,\ldots,P_j)\), using \(g=0\) if there are no nonzero directions. The new mark at \(x\) is unsafe **exactly when \(g(x)=0\) and \(P_0(x)\ne0\)**. If any direction evaluates nonzero, varying its coefficient reaches zero; if none does the evaluation is invariant. Thus two polynomials of degree at most \(d\) are sufficient for each marginal, with linear-in-\(k\) query time using Horner's rule. When \(g\ne0\), at most \(d-1\) distinct nonzero points can be unsafe: every direction has zero constant term, and \(g\) also has the root 0. When \(g=0\), the evaluation is deterministic and that bound need not hold.

Vandermonde independence at distinct nonzero points permits capping an edge's metadata at \(d\) distinct difference points (their kernel is then zero), or declaring a direct neighborhood infeasible as soon as it has \(d+1\) distinct points. With \(T\) epochs, \(R\) input marks, and \(h\) configured sites, reading and forming the capped constraints can take \(O(R+hd)\) field/table operations after site indexing. Affine linear algebra on spaces of dimensions at most \(2d\) gives \(O(Td^3)\) further field operations and \(O(Td^2)\) working words. Using polynomial Euclidean gcds does not change these bounds. The precomputed summary output uses \(O(Td)\) field words. This compares with dense literal elimination on \(Td\) variables; it is not a hardware benchmark or a claim against every sparse solver.

## Controls and limitations

Two threshold-three profiles over GF(7) have the same record counts: two direct points in each of two epochs, one observed difference on their edge. Direct point sets are \(\{1,2\}\) and \(\{1,3\}\). The possible normalization polynomial at each epoch is the degree-two polynomial with its two specified roots and constant 1. At \(x=1\) the two values agree, so the associated difference mark is compatible and the profile passes. At \(x=4\) their values differ, so the profile fails. Per-epoch and per-link record counts cannot distinguish these synthetic policies.

The independent original-variable rank replays check 2,394 path profiles and 16,248 single contingencies, plus 1,440 forest profiles and 9,346 single contingencies. Separate controls cover a 1,024-epoch path with 12,282 decisions and a 1,024-node star. The reference code uses small prime fields and stores explicit arrays; the theorem is over arbitrary finite fields. It does not claim deployed implementation, quantum query protection, safe sharing of real transcripts, or Lean verification.

The audit changes neither [FIPS 203 ML-KEM](https://csrc.nist.gov/pubs/fips/203/final) nor its security assumptions. It can be used when designing a custody layer for a 32-byte wrapping key viewed as a field word, with the independent fresh epoch and observation-model assumptions above. The mitigations are to protect the listed difference relationships and to preserve actually independent reset boundaries, not to assume secrecy from epoch counters alone.

~~~sh
python verify.py
~~~
