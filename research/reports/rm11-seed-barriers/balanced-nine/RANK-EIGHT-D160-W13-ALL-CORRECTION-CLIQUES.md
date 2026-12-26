# Compatibility limits on nine-site cuts using all thirteen corrections

This is a further exact reduction in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not Lean verification or an endpoint exclusion. Assume the XOR z of the spectral set is itself a spectral point. Among the 35,257 possible punctured spectra, the nine-site cuts using all thirteen local corrections must form a clique in an explicit graph. Their number is at most 14, and at most six in 32,466 of the classified spectra. In most cases, at least one low-pair nine-site cut must therefore use fewer than thirteen local corrections. The overall half-distance cap remains 160.

## Compatibility of all-correction cuts

A nine-site side contains z, because its size is odd and the full number of spectral sites is odd. Let t be the XOR of the entire correction set, and define a single adjusted sign bit on the spectrum by adding the linear evaluation against t to the spectral sign bit. A chart using all thirteen corrections has no collapsed pair and its local correction XOR is the projection of t. By the [nine-site coloop XOR identity](RANK-EIGHT-D160-W13-NINE-COLOOP-CIRCUITS.md), on this chart the adjusted signs equal the coloop indicator up to an additive constant. Normalize the adjusted sign at z to zero; since every selected side contains z, each chart then imposes specific bits, not a freely chosen inversion, on all of its nine points.

Two charts may both use all corrections only when these prescribed bits agree wherever their sides overlap. Thus the full set of all-correction charts lies in some clique of the compatibility graph. The complement of a clique covering every low-pair nine-side chart would have to consist entirely of repeated-pair directions. It is sufficient to test maximal cliques: enlarging a candidate clique can only shrink the complement, and each of the necessary high-pair cover conditions is inherited by subsets.

For original correction rank at most six the complement must have rank at most six. For rank seven it must either have rank at most six or have at most 24 points in rank seven, from the exact repeated-pair census. For rank eight, the repeated-pair set either spans at most six with size at most 21, spans seven with size at most 13, or is the twelve directions of four independent planes. A subset of the latter has exactly size minus rank additive lines, with pairwise disjoint lines. Rank-nine correction sets have repeated-pair span at most six and at most 13 repeated directions.

The exact maximal-clique replay on the classified spectra gives:

| Original correction rank | Spectra requiring a low-pair chart with fewer than 13 local corrections |
| --- | ---: |
| At most 6 | 35,127 |
| At most 7 | 31,366 |
| 8 | 31,506 |
| 9 | 35,127 |

These numbers exclude incompatible covers; a surviving cover is not claimed to be realizable by a thirteen-point correction set. Independent literal subset enumeration checks 180 clique fixtures and 96 clique-complement fixtures.

## Local-count replay

The four registered positive-index shards for the circuit-six, extra-15 negative, count-ten nine-site chart all terminate with zero signed-pin passes. The circuit-eight count-ten row was already excluded. For circuit four, three original positive-index shards finished and the last was split further. The exact list of positive placements verifies that only positive counts zero (one placement) and two (75 placements) occur. The unresolved residue modulo 16 is partitioned into the count-two placement and 64 count-zero negative prefixes. Completeness still requires every replacement shard to terminate. No new minimum of eleven is asserted here.

Use the classified code stream from the no-nine exclusion and pipe it to `bound-nine-all-correction-rank` compiled as C++20. The local replay archives have separate manifests; timeouts are not exclusions.
