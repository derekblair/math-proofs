# Localized Gram constraints at order eight

**Scope:** necessary constraints for a putative counterexample at edge cost 253/10000. This is not a new global bound, certificate of infeasibility, or Lean verification.

Fix a labeled root graph on k positions. Conditional on the root tuple, let f be an arbitrary real linear combination of extension flags and let A be a probe event with conditional probability at most a/b. Draw two independent extension tuples and one independent probe, all independent conditional on the roots. The expected product

    (a − b·1[A]) · f(first extension) · f(second extension)

conditional on the roots is (a − b·Pr[A])·E[f]², nonnegative. Averaging over occurrences of the root graph gives a positive semidefinite matrix indexed by flags. This is a localized square, not merely the probe cap integrated against more fixed root labels. Use k=3 for two extensions of two vertices each and k=5 for two extensions of one vertex each; both require eight positions. Sampling is with replacement. Equal-weight finite blowups give the usual injective-density limit on the same host coefficient table.

Two probe families give explicit signed rows:

- With a/b = 29/80, the probe is adjacent to a strict majority of a specified collection of roots. This event defines an independent vertex set, even when the roots have edges, as any two majorities intersect. The cap at this target is proved in [the earlier localizer note](MAJORITY-ROOT-LOCALIZERS.md).
- With a/b = 449/500, use any cyclic order of five root positions; the probe must be adjacent to both neighbors of some position in that order. The covered set maps homomorphically to a pentagon: equal and nonconsecutive labels have a common root witness. The roots themselves need not form a pentagon. [The pentagon profile bound](C5-MAJORITY-CLOSURE.md) applies since 449/500 exceeds (25 + √119)/40.

The grouped order-eight contraction has 719,220 integer transitions over 17 rooted types. The bank has 383 signed blocks, max dimension 50. It separates 162 block directions on the last iterate retained from the seven-root intersecting-family run; the largest coefficient-normalized violation was about 0.001998. That iterate was a numerical artifact, not a feasible SDP point or valid graph example. A float eigensolver proposed the directions; the signed contractions use integer coefficients. The [replay](check-signed-root-gram.py) independently recomputes 18 selected coefficient entries using all 40,320 permutations of each specified eight-vertex host, for 725,760 permutations in total. The replay is not an exhaustive proof of a global certificate.

The source baseline is [Razborov, More about sparse halves in triangle-free graphs](https://arxiv.org/abs/2104.09406). No priority claim.
