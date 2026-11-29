# A cyclic product closure for rho-labeled trees

## Status and comparison

The all-orders problem is the cyclic Kotzig conjecture, not the
stronger graceful conjecture or ordinary noncyclic Ringel. See
[Rosa's equivalence as quoted in Gallian, Nov. 2026, §3.2](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf).
[Montgomery–Pokrovskiy–Sudakov, arXiv v2 Thm. 2.1](https://arxiv.org/pdf/2001.02665)
prove the needed cyclic rainbow embedding for every sufficiently
large order, not every order. Current literature contains broad
graceful-proof claims, including [Gnang's preprint](https://arxiv.org/abs/2202.03178),
but I did not verify an accepted all-orders proof. This is a new
reduction candidate, not a claim of prior priority or full solution.
The closest directly checked constructions are [Barrientos–Minion
2016](https://ejgta.org/index.php/ejgta/article/download/132/pdf_31)
(attached caterpillars absorbing a bound) and their [2019 article](https://doi.org/10.33401/fujma.563563)
(adding leaves or length-two branches to graceful cores).
The product below uses only rho labelings and copies of arbitrary
rooted trees, but has a much more restricted multiplicity pattern.

## Product theorem

Let T be a rho-labeled tree with n≥1 edges and distinguished root r.
Let S be a rho-labeled tree with k≥1 edges and labeling g in Z_q,
q=2k+1. Choose q vertices s_0,...,s_(q−1) of S, with repetition
allowed, such that sum_i g(s_i)=0 in Z_q. Attach q copies of T to S
by identifying the root of copy i with s_i, with no further
identifications. Then the resulting tree U is rho-labelable.

Equivalently a rho labeling on an e-edge graph is injective
into Z_(2e+1) and the full list of signed differences of its
edges (each edge taken in both directions) is the list of all
nonzero residues, exactly once.

Put M=2n+1. Then U has qn+k edges, so the required cyclic
group has size Mq. Translate the given labeling f of T to have
f(r)=0 modulo M and choose representatives 0,...,M−1 (no CRT
coprimality of M,q is needed). Write a_i=g(s_i). By [Marshall
Hall 1952](https://doi.org/10.1090/S0002-9939-1952-0050579-7),
there is a permutation p_i of Z_q such that p_i−a_i also
permutes Z_q. Put the labels of core S at M g(s). For every
nonroot vertex v of copy i, use
```
f(v) + M·[(-1)^(depth(v)−1) p_i]_q,
```
where [.]_q is its canonical residue. The root of each copy
takes its already assigned core label.

Distinct base vertices have different labels modulo M.
All q copies of the same nonroot vertex fill distinct higher
digits, while core labels are injective in the root fiber.
Consequently the constructed vertex labeling is injective.

Every signed S-edge fills one different nonzero multiple
of M, by its rho property. Fix a signed edge of T. Its q copies
have the same residue modulo M, namely the signed f-difference.
For a root edge directed away from r, its higher-coordinate
difference modulo q is p_i−a_i; the opposite orientation
only negates this. For any other edge the endpoint signs
are opposite, so the higher-coordinate differences are
2p_i or −2p_i. All these lists are permutations of Z_q since
q is odd. An ordinary integer representative of the base
difference may contribute a fixed carry to its higher
coordinate; this does not affect permutation. Thus each signed
base edge fills exactly all residues above its own nonzero
residue modulo M. Base rho labeling says every such residue
belongs to exactly one signed base edge. Therefore the full edge
difference list is exactly all nonzero elements of Z_(Mq).

## Scope of the reduction

All q attachments to one vertex automatically satisfy the
sum condition. Thus a minimum-edge counterexample with N
edges cannot have a vertex supporting q identical rooted
pendant branches of n edges apiece when 2N+1=q(2n+1) and q>1.
Deleting those branches leaves the smaller k-edge core; both
it and the motif would be rho-trees by minimality. The criterion
also applies to distribution across the core when its rho
labeling has the specified zero sum.

The zero sum is necessary for this fixed-fiber template when
T has a root edge: the higher-coordinate labels of its child
over the q copies must be a permutation, and subtracting
the attachment labels must also give a permutation. Summing
these two lists gives the condition. Failure says nothing
against rho labelings of the tree in general. The entire
reduction is vacuous when 2N+1 is prime; it supplies no
practical effective all-orders bound and is not a plausible
sole route to resolving the conjecture.

## Controls and formal scope

`python check.py` verifies 848 exact lifts including 736
distributed attachments, using literal signed-difference counts.
One distributed example also verifies every edge of the
ambient complete graph is covered exactly once by cyclic shifts.
Instances include a subdivided 3-star, not just paths and stars.
These are controls of the construction, not a census of small trees.

`Fiber.lean` checks the integer fiber cancellation, base reduction,
and injectivity facts, the necessary zero sum in this
template, and the signed-difference-to-oriented-decomposition implication in Lean 4.27 plus mathlib, with standard
axioms. It does not formalize Hall's theorem, the graph-theoretic
construction, or the all-orders conjecture.
