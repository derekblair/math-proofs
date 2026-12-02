# Identical marked windows, opposite exact 1/3 signs

2026-12-02. [Finite-window approximation](THIN-POSET-LOCAL-BALANCE.md) has an unavoidable zero-margin issue for *specified* comparisons. For arbitrary L≥4, two connected posets of the same size and maximum incomparability degree five have the same marked pair at the same absolute positions and identical reference-order windows extending L−3 labels beyond a fixed core, but the pair is 1/3-balanced in exactly one poset. There is a maximum-degree-three analogue for the success of a fixed two-query Golden Partition strategy. These are not counterexamples to the existence conjectures. See [Pęczarski's statement of Golden Partition](https://cdm.ucalgary.ca/article/download/62349/46785/178291).

## The two remote tail types

In reference order put two tails of length L around a core. Within a usual tail only consecutive pairs are incomparable. In the capped tail all pairs among the three outermost labels are incomparable; other internal relations remain unchanged. First put all between-block comparabilities in place, then remove the left tail's last label < x for a minimal core x, and z < the right tail's first label for a maximal core z. These deletions remove cover relations of the ordinal concatenation and preserve transitivity. The connected incomparability graph has one bridge on each side. The left and right caps mirror each other.

For a tail let v be its total number of extensions and u the number where the port nearest the core is at its reference end. In either type an outer cap of size three is followed by singleton additions, connected by one deleted comparison at each extension step. Each old extension permits the unswapped order and an additional choice swapping the last and new elements iff the old port is at the end. Thus (u,v) goes to (v,u+v), with seed (2,3) for usual length three and (2,6) for capped length three. The polynomial C=v²−uv−u² changes sign at each step, yielding C=(-1)^L in the usual case and C=−20(-1)^L in the capped case.

Given a core extension there are four possibilities: no swap, left bridge swap, right bridge swap, or both. A bridge swap requires its two labels to be at their adjoining ends of their blocks, since only those two labels can cross the boundary. The ports x and z are distinct in both examples, so the two switches commute when both are eligible. Therefore core extension counts in columns (all, x first, z last, both) carry weights (v²,uv,vu,u²).

## 1/3 sign for the same pair

On labels 0,…,5 use predecessor masks (0,0,0,1,2,15), x=1 and z=4. Mark the event 4 before 3. The total core extension counts in the four columns are (42,15,12,3); counts in the event are (15,8,0,0). Write T=42v²+27uv+3u² and Q=15v²+8uv. Then

    3Q−T = 3C,        2T−3Q = 39v²+30uv+6u² > 0.

The pair is balanced exactly when C≥0. The deviation from 1/3 is C/T. The cap change flips it while preserving the marked window, absolute positions, and order 2L+6. The full incomparability degree is five.

## Exact Golden Partition sign for two fixed queries

On labels 0,…,3 use 0<2 and 1<3, x=0 and z=2. Query 0 before 1, then 1 before 2. The rows (false-false, false-true, true-false, true-true) have columns respectively (0,0,0,0), (3,0,2,0), (1,1,0,0), (2,2,1,1). Here T=6v²+6uv+u². For a cell of count q with sibling count q', the intermediate branch has q+q' extensions. The Golden Partition inequality t₀≥t₁+t₂ for that answer sequence is therefore 2q+q'≤T. For the four cells the slacks, divided by v² and with t=u/v, are

    3+4t+t²,     2t+t²,     2+t,     1−t−t².

Only the last can switch sign; its unnormalized slack is C. Thus the exact fixed-query strategy succeeds exactly when C≥0. Both variants have order 2L+4 and incomparability degree three, with the same marked positions.

## What this rules out

The two variants differ only within the three outermost labels on either side. In both examples v grows as Θ(φ^L), where φ is the golden ratio, and the exact sign gap has magnitude Θ(φ^(−2L)). Thus a procedure returning the exact decision for a specified query from only this marked window, even supplied with the full order and absolute marked positions, cannot work. For example every radius through L−3 on these centered instances is insufficient. This is a restriction on observations, not on exact transfer or global algorithms that inspect the ends.

Even the total number of linear extensions can be supplied without resolving the ambiguity, if connectedness is not required: for each gadget pair A,B use the equal-size alternatives A⊕B and B⊕A, and query in the first block at the same position as before. Both counts are e(A)e(B), and ordinal product leaves the compared statistics unchanged. The marked windows and maximum degree bounds carry over. The connected examples above do not require this extra count to agree.

Reproduce with node check-cassini-zero-margin.js. Ideal enumeration checks 227 base variants and 714 exact cell counts, 128 matched windows, 126,232 relation-transitivity checks, and 28 additional same-total ordinal variant pairs. The core and tail proof is written, not verified in Lean. No literature priority claim. The exact threshold for the *maximum* over all comparisons, and whether an appropriate strategy exists, are not decided by these examples.
