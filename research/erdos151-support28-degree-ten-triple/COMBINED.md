# Degree-ten triple: complete profile exclusion at support 28

In the order-62 branch for Erdős #151, the support-28 selected
degree multiset with three exceptional degree-ten vertices and
25 degree-eight vertices is excluded. This is one degree profile,
not all of support 28, order 62 or the conjecture.

The four possible graphs on the three exceptional vertices are
covered as follows:

- Independent: the previous independent-triple packet.
- One edge or two-edge path: the nontriangle packet, with two exact
  modes and no cap/terminal events.
- Triangle: the earlier exact triangle packet leaves only an
  all-Wagner ordinary-link case with exceptional edge codegrees four.
  The pure-vertex theorem reduces it to the q=0 outside shell with
  at most seven extra visible edges. The successive packets below
  reduce the extra-edge count to at most 4, 3, 2, 1, then exclude 0 and 1.

Use the linked or neighboring packet's own replay recipe rather than
the summary as the certificate. The remaining A6 profiles with more
exceptional vertices, and any uncovered other-surplus profiles, are
not included. There is no Lean certification. Cold source-only runs
for the independent and narrowed triangle packets previously passed;
the latest full nontriangle and final source wrappers were started.
