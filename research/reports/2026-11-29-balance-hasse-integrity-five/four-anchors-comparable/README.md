# Four comparable anchors with singleton components

Assume the four chosen anchors are not an antichain. The induced order on the anchors is one of the 15 enumerated nonempty forms under relabeling. Every nonanchor vertex has a signature (L,U), its sets of lower and upper anchors. These are respectively a downset and an upset, disjoint, and every L anchor precedes every U anchor. Any nonanchor comparison has a Hasse path through some anchor, so constraints with the anchors recover all comparisons. Two equal signatures give an order automorphism swapping the vertices, hence a balanced pair. An empty signature is an isolated vertex; one can handle it by induction in this branch (deleting it preserves all four anchor data) and uniform insertion, or, if the remainder is a chain, by pairing with a middle element of that chain. A disconnected Hasse graph causes no additional issue. With small orders ≤14 handled separately, only masks selecting at least 11 of the nonempty signatures need be scanned.

Independent continuous uniform times, restricted to all order constraints, give uniform linear extensions because each order cone has equal volume. Given the order of the four anchor times x0<x1<x2<x3, each outside time lies in the interval [x_l,x_u], with x_-1=0 and x_4=1. Products of interval lengths then give exact order weights. The code scans a superset of feasible signatures, so no extra consistency filter is necessary. One-sided factors use x_i or (1−x_i); each mixed x_u−x_l is expanded by selecting +x_u or −x_l. The generator uses all masks of signatures, anchored at their canonical poset form.

The moment table stores floor(2^110 times the integral of a product of powers of x_i and 1−x_i). Generation uses exact factorial-basis integration: multiplying x^i/i! by x^a(1−x)^b and integrating contributes (−1)^e binom(b,e)(i+a+e)!/i! to the coefficient at i+a+e+1. Evaluate at 1 and divide exact integers. In the scan, mixed-sign sums carry one unit error per expanded term, combined by triangle inequality. Conservative interval cross products then prove the inclusive 1/3 and 2/3 conditions. Anchor-vs-outside fallback clips the interval; for two outside intervals [a,b], [c,d], twice the area of times first<second is (d−a)_+²−(c−a)_+²−(d−b)_+²+(c−b)_+². These four integral terms use the same outward error certificate. Missing moments in this fallback are generated exactly on demand by the same recurrence, then floor-scaled by binary long division.

Overflow audit: the eight exponent places have single digit maximum 8,8,8,8,1,2,4,6 for unmodified signatures, with at most two more queried degrees per digit. A query removes its original one or two factors before replacing them. For an actual moment, degree ≤23 and total degree plus four integrations ≤27 (code permits 28). In factorial-basis generation, along an expansion path the factorial ratios telescope to at most 28!; intermediate signed sums are bounded by 2^23·28!<2^128 (in fact below signed 2^127). Final scaled division avoids shifting a factorial-sized bigint. Scaled signed expanded terms use at most 2^11 terms, each at most 2^110/24, and at most 12 orders, safely within signed 128 bits even before cancellation; fallback takes at most four such area terms. No floating-point arithmetic is used.

Reproduce in this directory:
    python forms.py > forms.in
    python vol.py
    g++ -std=c++20 -O3 scan.cpp -o scan
    g++ -std=c++20 -O3 fallback.cpp -o fallback
    ./scan < forms.in > scan.out
    ./fallback < forms.in > fallback.out
    python verify.py

Completed 20,231,234 masks over all 15 forms. The anchor stage left 527,508; fallback certifies 526,398 anchor-outside and 1,110 outside-outside. Zero unresolved masks. This certificate is for the comparable four-anchor branch only, with model reduction written but not Lean checked.
