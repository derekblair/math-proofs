# At most four subplanes in a Tomar order-12 maximal arc

**Conditional theorem.** Let a projective plane of order 12 contain
an order-three subplane, and let K be the union of that subplane and
its free points, the resulting 40-point maximal arc. Then K contains
at most **four** order-three subplanes. This is the same arc-specific
quantity that Tomar's Theorem A bounded by 14. It does not rule out
the ambient plane, any lone order-three subplane, or maximal arcs with
fewer order-three subplanes.

## Geometric scope and exhaustive split

Use [Tomar, Theorem A and Corollary 3.2(ii)](https://hexagonmath.org/pdf/2611.00389v1).
The arc is an induced Steiner 2-(40,4,1) design and no line lies in
three of its order-three subplanes. For any chosen order-three
subplane P inside K, an ambient line of P meets K in its four P
points, so no point of K−P lies on a P-line; all 27 points in K−P
are free for P. Tomar's free-point count shows P has the same
whole arc K. Thus each necessary tangent-resolution test applies
with any chosen subplane as the base, not just the original one.

Within the induced design, an ambient line not contained in P
meets it exactly once: at any outside point the joins to the 13
P-points are distinct and exhaust its 13 lines. Two distinct selected
subplanes intersect in one line. For completeness, if their
intersection has s points and x common lines, counting occurrences
on the 13 lines of the first gives 4s=13+3x. If s≥2 their
intersection is closed under the pair lines and so s(s−1)/12
is integral. Of the candidate sizes 1,4,7,10,13 only 4 is consistent
with distinct planes and x≥0.

If K had at least five subplanes, select any five. The [five-plane
membership classification](../tomar-five-plane-zero-skeletons/README.md)
reduces this to precisely two profiles A^4C and C^5: the only
other arithmetically feasible profile B^5 is excluded by the
unique depth-five point and its zero-pair lines. The [mixed A^4C
branch](../erdos723-tomar-five-mixed-exact/EXACT.md) is already closed
by its sixteen complete exact shards and Tomar's global line cap.

## Pure C^5 closure, two independent search routes

The [zero-line classification](../tomar-five-plane-zero-skeletons/PURE-C5.md)
reduces pure C^5 to sixteen Petersen charts. The two routes here use
the same literal 16 chart IDs (the files in the two chart directories
compare byte-identically) and distinct ways to normalize singleton
copies and search for completions.

- [Charts 01–15](AMBIENT.md) use ambient exact pair cover with a
  necessary partial class test. The combined 70,190,342 visited
  nodes finish without any emitted cover; there is no cutoff.
- [Chart 00](factor/STATUS-00.md) uses the [exterior–interior
  factorization](factor/PROOF.md). It completes all 15,508 exteriors,
  representing 120,590,208 interior presentations. A candidate that
  fails any matched orthogonal resolution cannot occur. Exactly one
  presentation survives all twenty matched tests. It independently
  passes all sixty-five individual (matched and unmatched) tests,
  but all 130 lines lie in four closed subplanes, forbidden by
  Theorem A. The literal graph is exactly PG(3,3), via the explicit
  checked point map in `literal/PG33.log`. No candidate remains.

Together these are all possible five-subplane membership cases.
Neither compatible combinations of resolutions nor a whole-plane
construction need be assumed from a successful local test: the
algorithm rejects using necessary conditions only.

## Replay and limits

Run `bash replay.sh` from this directory using GNU C++20, Node.js
and standard Python. Set JOBS for the fifteen ambient charts, which
may take substantial CPU time. The factorized chart 00 has a
separate portable replay in its subdirectory. The manifest and
recorded logs permit lightweight exact provenance checks without
claiming log inspection is a fresh search.

Lean 4.27.0 checks literal pair incidence and three closed subplanes
on one line in `literal/PureNearMiss.lean`. The factor packet also
includes an axiom-free four-subplane witness on that line. These
are literal certificates for rejecting the one survivor, not a Lean
formalization of either C++ exhaustion or Tomar's geometry. All
enumerations are finite and replayable, with no timeout assumption.
The unrestricted order-12 existence question is not resolved.
