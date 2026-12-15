# Beyond a bridge: a two-edge-cut stencil with a 4-connected host

This extends the bridge-smoothed four-component theorem in this directory. Keep exactly the six consecutive vertices (A,B,C,B,C,D), a blue B triangle b1,b2,b3 with remote b3 and its red neighbors outside the window, and the C chord. Smooth b3 to red cap e and blue cap g, delete the window, and use the same fourteen-port labels and three phantom pairs (3,7),(4,8),(5,9). Suppose the actual K instead has a cut consisting of exactly two separately labelled edges, e and one original blue edge f. The following seven shore types force a second Hamilton cycle of the original simple quartic:

    3, 5, 12291, 12293, 1031, 4103, 8199

where the decimal bitmask is the real-port shore containing red port 0. All three original blue path pairs are 1–2,6–10,12–13; precisely one is split, since f is the sole blue crossing. Port 11 is in the other shore. The seven types are among 24 possible masks under those restrictions.

**Proof and exact finite certificate.** Each actual local path component crossing the cut uses at least one of its two cut edges; the two edges are partitioned by the decomposition. Thus the number of real matched port pairs crossing the shore is at most two and even (each shore has an even number of real ports). If zero, e and f must have the same side color, since a spanning-cover path with one crossing has endpoints on opposite shores. If two, each such path uses exactly one cut edge, so the unordered colors of the two crossing paths equal the unordered colors of e,f. Allow either allocation when the two colors differ. These necessary conditions deliberately overapproximate actual local partitions; no stronger path structure is assumed.

The independent certificate replay enumerates every such state (both side names, and all allowed e/f colors), and produces the seven affirmative affine stencil lists. A weight is a nine-bit mask: the previous eight-bit expression (constant, six relative cap-color differences, and e-color difference) plus bit 8 times the f-color difference relative to cap 0. There are respectively 8,12,18,14,18,18,10 templates for the shore list ordered as 3,5,12291,12293,1031,4103,8199. Templates are reproduced as literal labelled port matchings, not solver output taken on trust. For each non-good state the XOR of the compatible connected weighted contributions is zero; for the planted state e red, f blue the coefficient is one. Good means either side is a valid spanning path cover of the original six red window vertices joined into one cycle, and ec XOR color(g)=1. The independent checker uses all 32 literal internal red-edge subsets and direct graph connectivity.

Since weights are still affine in edge-color differences, the same Thomason even decomposition argument applies to every effective quartic caped graph, including possibly parallel labelled edges. The good-state exactly-one-cap condition gives a literal original Hamilton cycle by restoring b3 along the one used cap. Under uniqueness every good state must be planted and the aggregate coefficient is odd, contradicting the even weighted sum. This proves the seven conditional shore cases in arbitrary graph order. The other seventeen cases are not proved here; the tested restricted affine template search did not return a positive certificate for them.

## A 4-connected specimen with no whole-component interval

Order 18, red numeric Hamilton cycle, four blue cycles in cyclic order

    A: 0,12,14,6,8
    B: 1,3,11
    C: 2,4,9,7,10
    D: 5,15,17,13,16.

The remote B vertex is 11; the smoothed red cap is e=10–12. Window 0…5. The actual K cut between the suffix 12…17 and prefix 6…10 consists exactly of e and blue edge f=6–14. Real-port shore mask is 12291 (the pair 1–2 is split, D entirely on the left, C entirely on the right). Every two- and three-vertex deletion stays connected; no nonempty proper union of blue cycles is a red interval. The remote B vertex is not at red distance two from either other triangle vertex. Thus the new criterion is not confined to the earlier low-connectivity or local triangle-absorption reductions.

Exact literal replay: 800 original Hamilton cycles; all 18 capings effective, 416 unordered Hamilton decompositions, 226 with weight one (each caping's weighted count even); 95 direct lifted cycles via the exactly-one condition, including an alternate with edge set

    7–8,9–10,12–13,14–15,15–16,16–17,14–6,9–7,17–13,
    10–11,11–12,0–8,5–6,0–1,1–2,2–3,3–4,4–5.

The finite state replay checks 122,880 states across the seven types, of which 115,308 are non-good. The general graph proof is written above; this extension's coefficient table has not yet been checked in Lean. The earlier bridge-only table is separately kernel-checked. This is not a general four-component result or a priority claim; actual Google access failed, and the primary parity lemma is the [Thomason 1978 theorem](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf).
