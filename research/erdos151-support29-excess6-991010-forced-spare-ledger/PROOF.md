# Forced exceptional spares and coupled high-inventory ledger (9,9,10,10)

**Scope.** This is an independent local ledger for the support-29 surplus-six degree profile (9,9,10,10,8^25) in Erdős #151 draft #179. It is not a full profile elimination or a theorem about all order-62 graphs. We use F, the edge-minimal non-two-colorable triangle core, not the ambient graph. Let E={A,B,C,D}, with A,B the degree-nine exceptions and C,D the degree-ten exceptions. Edges of F with codegrees 2,3,4 are low/mid/high. The linked A=6 [four f9 and nineteen f10 rows](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md) are literal inputs. The 112 input words use edge order AB,AC,AD,BC,BD,CD, with digits absent 0 / low 1 / mid 2 / high 3. The exact input bytes are pinned in the manifest.

This packet incorporates the already-sealed two f9 shared-witness and augmented ten-parent shape screens as a baseline, not as an additional 22-word contribution. Their proof is in the augmented-ten packet (manifest SHA 272d9c9c1ce097b185003c1b33cffce9c6f19e29d183950d021690c7b3331172). We require no unpublished worker or result, and do not count later prior-proof overlap.

## Low-spare charging

Ordinary high-bearing vertices each have two independent high slots, and send their two low edges toward the two common slots of those highs. An ordinary sender of a low edge uw therefore has high edges to the two common witnesses of uw. If both these witnesses also have high edges to u, each has adjacent high slots u,w, and hence cannot be degree eight or nine. Consequently:

> For any exceptional center u, a low edge from u to an ordinary vertex, whose two exact witnesses both have high edges to u, is not sent by an ordinary sender unless both its witnesses are C,D.

The exception is permitted only at u=A or B, with both their f10 neighbors high and those exact marked positions the low slot's two adjacent high slots. At u=C or D its own label cannot be a witness, so every such ordinary low slot costs a spare. These forced ordinary spares are all distinct: each has a unique exceptional endpoint, and internal exceptional lows are not included.

For a direct example, in typed word `103303` the shared witness signature of low AB cannot be 44 on either f9 side. At A the known high AD is not an AB witness (BD absent); at B the known high BC is not an AB witness (AC absent). Since any f9 with a low has exactly two high slots, 44 would require that very high slot to be a witness. Thus each AB-side slot signature is 33. The unique f9 row with such a low slot has two other low slots, both with two adjacent high slots. No other internal exceptional edge is low, so this forces four distinct spares. Here CD high makes every P_CD and ordinary reciprocal impossible, so x=3,d=0,k=1 and the ledger below allows only two spares. Contradiction, independently of the computation.

## Coupled exceptional charts and reciprocal inventory

For each exceptional center enumerate its possible atlas row and injectively mark all its actual exceptional neighbors into that row. Slots must have their given codegrees, and the induced adjacencies among marked slots must equal the given exceptional word. All remaining slots are ordinary. Keep (i) the number h_e of ordinary high slots at e, (ii) the count of forced ordinary spares just proved, and (iii) for each marked exceptional neighbor f, the count v_ef of ordinary high slots adjacent to its slot. The last number counts ordinary witnesses of ef with high edges to e. Such a witness cannot be counted at both ends, since its two high slots would be adjacent. Thus each positive ef requires v_ef+v_fe at most its codegree minus its number of exceptional common witnesses. This checks fixed exceptional witness types through the marked adjacency/codegree constraints before the ordinary deficit comparison.

For a proposed ordinary reciprocal-group shape T with p vertices and d edges, require each actual f10 chart record to have an unmarked subset of ordinary high slots inducing exactly T. These are the candidate P_CD vertices, and the condition couples the shape with the SAME chart used for high counts, codegree-witness budgets, and spare charges. In either parent chart, each candidate p-vertex already has as common slots its neighbors in T, plus every marked f9 neighbor adjacent to it that sees both C,D. The known aggregate cannot exceed two, since an ordinary p-vertex has exactly two common slots of its high C,D. Each such marked f9 vertex joins the p-vertex low, with actual common witnesses C,D. Its f9 low-slot signature is 33 or 44, so its edges to C,D must both be mid or both high. This is a necessary one-parent check; the code deliberately does **not** assume arbitrary independently chosen labels in the two parent charts can actually be glued.

Subtract p from both h_C and h_D; this reserves each two-high parent incidence of the unique reciprocal-capable group exactly once, leaving h'_e. Every remaining ordinary vertex with two exceptional high parents consumes two seats, one each from labels e,f joined by a nonedge of F[E], since its high slots are independent. The pair C,D cannot be used again, because its exact group has already been reserved. Thus maximum integer pair packing across the five other candidate label pairs leaves a provable minimum Q_min ordinary one-parent vertices. Explicitly choose integer m_ef≥0 supported on the allowed unordered pairs, with sum_f m_ef≤h'_e at each e, and minimize sum_e h'_e−2 sum_{e<f} m_ef. This finite integer relaxation drops restrictions on whether particular high slots can coexist; dropping such restrictions cannot raise the Q lower bound. Actual Q is even: the ordinary-only high-edge graph has degree one at Q, degree two at R (ordinary high-bearing vertices with zero exceptional parents), and zero at all others. Equivalently Q has the parity of sum h'_e, so odd input is discarded rather than rounded. The code's two implementations of this integer minimization are grouped allocation by unordered pair type and a memoized single-seat recursion in which the first present label seat is left unmatched or paired with all possible later labels.

## Exact algebraic ledger

Let P,Q,R count ordinary high-bearing vertices with 2,1,0 exceptional high parents. Write d for ordinary reciprocal lows, x for high and k for low internal exceptional edges, and s for lows neither internal E nor sent by an ordinary vertex. Every ordinary sender sends exactly two. Any duplicate ordinary sends come from the unique C,D witness pair and form precisely an edge of the ordinary group T. Thus

```text
H = 2P + 3Q/2 + R + x
L = 2(P+Q+R) - d + k + s
Q/2 + R + s = x + d - k - (H-L) <= x+d-k.
```

The last inequality uses Seymour's minimal non-two-colorable hypergraph count through the pinned core prerequisites, which give L≤H. Under each exact four-row projection, s has the distinct forced lower bound above, and Q≥Q_min. Discarding R≥0 is a safe relaxation. Reject the shape only when every projected exceptional-chart tuple fails a necessary check. These rules do not prescribe or count any extra bridge sent by an exceptionally centered vertex.

## Exact replay and scope

The independent projected-row traversal first recursively marks codegree-compatible distinct slots checking adjacency incrementally, and in the second version takes the full Cartesian product of codegree-compatible marked slots and filters distinctness and all adjacency at the end. It independently traverses submasks vs binary subset recursion for T. The resulting per-exception projection sets are compared verbatim. Compatibility is evaluated prefix-wise in one mode and at the complete four-row projection in the other, with the distinct exact pair allocation methods above. For every word compare the entire allowed shape set, not just its size. A retained chamber such as `133330` checks that the solver need not reject; passing this necessary local gate is not a graph witness. The positive arithmetic regression `000003` retains the empty shape; it specifically requires nontrivial valid high-seat pairing and would have failed under the rejected exploratory unmatched-prefix prune. The final recursion never discards a nonzero unmatched prefix merely because the best complete result is smaller.

Of the published 112-word input, the earlier baseline AB gate excludes four. The new dual replay excludes **22 additional words**, tightens the shape set in **39**, and leaves **47** unchanged relative to the previous shape gate. It does not claim any particular overlap with later worker completions. The complete per-word JSON Lines are in `REPLAY.log`; for example `122330` permits only ordinary path P3. The precise receipts are two independent optimum evaluations of the stated local model; this is a computer-assisted local prerequisite, not end-to-end Lean.

```sh
set -euo pipefail
sha256sum -c SOURCE.sha256
node control.js roster.csv | diff -u REPLAY.log -
```
