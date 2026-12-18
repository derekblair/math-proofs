# A three-column reduction also fails in the remaining thirteen-correction case

In the nonpunctured thirteen-correction endpoint for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), no triple of spectral columns can be replaced by two columns of the same XOR while keeping the resulting even code's nonzero weights between 10 and 18. This strengthens the [two-column merge obstruction](RANK-EIGHT-D160-W13-NONPUNCTURED-MERGE-BARRIER.md). It is a necessary condition, not a proof that the entire nonpunctured case is impossible. No Lean verification or change to half-distance 160 is claimed.

## Exact reverse census

A putative reduction gives an even [26,8,10] code with maximum weight 18, distinct or repeated columns allowed. The same [published exhaustive classification](https://www.mdpi.com/2227-7390/13/15/2491) and [v2 generator dataset](https://zenodo.org/records/16419741) supply all 35,323 eligible parents, including the 66 with one doubled column. For every parent, invert a reduction by choosing the two columns p,q to remove and all triples a,b,c of distinct nonzero columns with a+b+c=p+q. The remainder after removal must be disjoint from the new triple.

For a weight-18 parent word:
- If it hits neither removed column, it must hit none of the added triple.
- If it hits exactly one removed column, it must hit exactly one added column.
- If it hits both removed columns, it cannot increase, since the count on the added triple is even.

The first two cases also guarantee that all weight-18 directions not hitting both removed columns survive at weight 18. Their set can therefore be checked against necessary repeated-pair rank and cardinality bounds before exploring additions. Of 11,460,175 parent-column pairs, 6,646,637 fail this necessary check. For the remaining pairs the exact bit filters and weight updates yield 149,388,538 eligible split occurrences. Every 271st occurrence is also verified by literally recomputing all 255 nonzero weights. All 16 parity-compatible local input/output patterns independently give the same maximum-weight test.

Among those occurrences, 149,388,535 have a rank-eight set of nine-site normals of size at least 14. They cannot all be repeated correction-pair directions. The only remaining occurrences are:

| Parent record | Split size of nine-site direction set | Rank | Additive lines |
| ---: | ---: | ---: | ---: |
| 29110 | 22 | 7 | 2 |
| 435671 | 18 | 7 | 0 |
| 551232 | 22 | 7 | 2 |

The two size-22 sets have the same linear weight distribution. For each target, compare the ordered list of all 128 linear character weights with those of each [realizable rank-seven repeated-pair bitmap](RANK-EIGHT-D160-W13-PUNCTURED-NINE-LOW-PAIR.md). Deleting k points changes each character weight by at most k and never increases it. The same interval bound holds entry by entry after sorting, since coordinatewise order implies order-statistic order. Of 107,541 normalized bitmaps, 8,549 are large enough for the size-18 target and 30 for size 22. None satisfies even the sorted interval bounds. Both the C++ replay and an independent Python calculation reject all three occurrences.

## A local obstruction for a remaining spectrum

Let A={a,b,c} be any triple of spectral columns in a remaining candidate. If a weight-ten word hits all three, that triple cannot be reduced: either replacement pair of the same XOR is hit once, decreasing the weight from ten to eight. Otherwise a reduction would be possible if the following binary linear equations for p were consistent:
- d(p)=1 for each weight-ten direction d hitting exactly two of A.
- d(p)=0 for each weight-18 direction d missing A.

Indeed, choose the second column as q=p+a+b+c. Parity handles the other cases, and all intermediate weights stay within range. The code remains even and retains dimension eight; hence it belongs to the classified length-26 parents. This is impossible by the census above. Therefore every triple not covered by a common weight-ten word must produce an inconsistent binary system. This is an additional concrete condition on any surviving spectrum, not an assertion that no such spectrum exists.

## Reproduction

Build `classify-26-8-even-spectrum-merge-parents.cpp` from the prior change and the included `nonpunctured-even-three-column-extension-pruned.cpp` in C++20 mode. Feed the original v2 archive member `MDPI_Optimal codes hulls_groups/GF_2/26_8_10_aut.2_m` (archive SHA-256 `7b5afdec256045db9b614865aa50e3029f65ebed47f313510c18fcad13bc4d61`) through both binaries in sequence. Generate the rank-seven correction bitmaps using the sources and relation dimensions in the punctured-case report. Pipe the combined stream into `python3 three-column-weights-independent.py three-column-rank7-targets-1302.txt`. The target rows and normal lists come from direct 255-word evaluations of the three surviving splits.
