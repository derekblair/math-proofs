# A split Tomar auxiliary limits the compatible family to three lines

**Finite, catalogue-assisted result.** In a Kirkman triple system on 27 points with thirteen base classes labelled by the points of PG(2,3), let distinct auxiliary resolutions be supported on the complements of distinct projective lines (four omitted roles each). Each auxiliary parallel class uses exactly one triple of each non-omitted role. Suppose distinct auxiliary resolutions are compatible in the sense that any two of their parallel classes share at most one triple. If any one auxiliary has omitted-triple graph (3K_9), the family has at most **three** auxiliaries. If a family of three has a split auxiliary, the three omitted lines are concurrent and all three omitted-triple graphs are (3K_9). A literal positive control certifies sharpness. All such triples have the same underlying Steiner triple system up to point isomorphism (not a claim about simultaneous base/auxiliary isomorphism).

This is a statement about abstract compatible auxiliaries, not a resolution of the order-12 projective-plane problem. It does not exclude four or more **nonsplit** auxiliaries. It uses the published Egan–Wanless species classification plus two no-cutoff enumerations below. Lean checks an explicit genuine sharpness fixture, not the universal negative census.

## Reduction to 7,420 directed arrays

Choose one split auxiliary, and call its omitted mask (S). The three components of its omitted-triple graph are the fibres. Every omitted triple is inside one fibre, and every pair in one fibre already occurs in an omitted triple. Hence every retained triple meets each fibre once and every pair of points from distinct fibres occurs exactly once in the retained triples. Each of the 81 retained triples now has five coordinates: three point labels (one in each fibre), the retained base role, and the held auxiliary parallel-class tag. Any two coordinates determine a unique retained triple: two point coordinates by the Steiner property, a point coordinate and either of the final coordinates by the appropriate parallel partition, and the final two coordinates by orthogonality. This is OA(81,5,9,2), equivalently three MOLS of order nine up to species.

Egan and Wanless classify **all** species of order-nine three-MOLS, with 232 maximal and 139 nonmaximal species. Applying any species equivalence maps rows bijectively, permutes the five columns, and independently relabels each of the five alphabets. For each representative we consider all twenty ordered placements of (base role, held auxiliary tag); the order of the three remaining fibres is irrelevant by relabelling whole fibres and is fixed once in the input. Role and tag names can be relabelled freely. The assumed projective incidence is used initially only to imply intersection size one; the search does not need to canonicalize that incidence. This is why the directed charts suffice without stronger plane-based symmetry assumptions.

## Exhaustive reconstruction and search

1. Every other auxiliary omits exactly one internal (held-omitted) role and exactly three of the nine cross roles, since its omitted line meets the held one in one role. Therefore its nine auxiliary classes each consist of six retained cross triples and three internal triples.
2. Enumerate every six-cross-triple packet of a given retained six-role set. These six triples use different base roles and, by compatibility with the held auxiliary, different held tags. They are pairwise point-disjoint. The uncovered three points in each fibre have no alternative: they are the three internal triples of the packet. Conversely this choice gives a parallel class if its three internal triples exist and belong to three distinct retained internal roles.
3. Pick an exact cover of the 54 retained cross triples by nine packets. In each fibre, their nine internal triples must be the complement of one parallel class in an STS(9). There can be no repeated point pair. Covering the 36 pairs with triangles enumerates all 840 labelled STS(9); every one has four parallel classes partitioning its blocks, and the 3360 nine-block complements are distinct. This proves exact reconstruction (or rejection), including the missing parallel class. The 36 possible alignments of the surviving local roles of fibres 2 and 3 to the four local roles of fibre 1 are tested, with the omitted class fixed to the same role in all three. Reject an alignment when a row repeats one of the other three roles. This pins the entire base resolution, not just the underlying STS.
4. For different supported masks on one identical complete base resolution, check pairwise one-role mask intersections and compatibility by counting exact common triples in all 81 pairs of classes. The common intersection of the known three masks then decides concurrency. In checking for a quartet, require only pairwise mask intersection one, a **relaxation** of an actual PG(2,3) embedding, so rejecting even all relaxed quartets is sufficient. For triple positives, an independent Python checker constructs actual PG(2,3) labels using normalized F3 vectors and tests the full STS, all base and auxiliary partitions, distinct omitted masks, compatibility, and all three omitted graphs. Thus merely relaxed geometry is not being represented as a positive witness.

### Agreement and integrity

Both engines process 7,420 charts with no time, node, depth, or witness limit beyond the exhaustive problem constraints. The first (fixed.cpp) enumerates by base role, uses minimum viable columns and a fibre-net bitset, and rebuilds from uncovered pairs. quartet.cpp adds explicit pairwise-compatible quartet checking to the first on all five charts with a triple. The second (independent.cpp) enumerates by held tag, picks the least uncovered cross triple at each cover step, and uses a separately generated full exact STS complement lookup; it checks triples and relaxed quartets directly on **all** charts, with fully specified aligned bases. No C++ assertions are disabled. The independent engine counted 40,474 individual retained-line alignment records across all charts and processed 12,090,329 exact-cover nodes. The two count conventions differ: the first counts chart pairs admitting an alignment; the second counts actual aligned hits within a chart. Neither is a count of isomorphism types. They agree exactly on the five charts where a third auxiliary exists:

| Chart | First chart-pair hits | Independent aligned hits |
|---|---:|---:|
| 040-3-4 | 6 | 6 |
| 041-3-4 | 6 | 6 |
| 266-3-0 | 6 | 12 |
| 294-3-4 | 12 | 12 |
| 295-3-4 | 6 | 6 |

No nonconcurrent triple, mixed split/nonsplit triple, or relaxed quartet occurs. The C++ graph profile tests largest component size = 9. Every omitted graph is 8-regular (four STS base roles give eight distinct neighbors at each point); therefore this is equivalent to three complete components of size nine. The Python checker directly checks the three exact component sizes for its printed raw controls. The independent engine outputs all seven distinct positive labelled substrates across the five directed charts. The isomorphism checker gives a point bijection for each to the 040-3-4 substrate, extending each proposed three-point image under Steiner closure and checking all 117 image triples. This classifies underlying STSs only, not the resolved KTS or simultaneous configuration. Lean additionally verifies the raw positive fixture from 040-3-4, including genuine concurrent point/line labels and a partition of each omitted graph into three complete 9-sets.

## Replay

Requires Python 3.9+, GNU g++ with C++20 and 128-bit integers, GNU xargs/coreutils. Prepare the two author's public text files next to replay.sh, using their exact published bytes:

```sh
curl -L https://users.monash.edu.au/~iwanless/data/MOLS/maxMOLS9.3.txt -o wanless-max-rows.txt
curl -L https://users.monash.edu.au/~iwanless/data/MOLS/nmaxMOLS9.3.txt -o wanless-nmax-rows.txt
sha256sum -c SHA256SUMS  # archive contents
sha256sum -c INPUTS.sha256  # public raw sources (canonical OA digest is mandatory)
JOBS=4 ./replay.sh
```

If the web server changes whitespace, match the provided input hashes or recover the same canonical OA hash using catalogue_data.py; rows are nine letters in each source and the parser ignores whitespace. The source archive does not mirror the catalogue. For the ordinary Lean 4.27.0 positive check, with matching Mathlib available:

```sh
LEAN_PATH=.:$LEAN_PATH lean -o SplitControlData.olean SplitControlData.lean
LEAN_PATH=.:$LEAN_PATH lean SplitControl.lean
```

The fixture is generated from the replay using `python3 mkcontrol.py`; it can also be checked independently without the catalogue.

## Primary sources and scope relative to prior work

J. Egan and I. M. Wanless, *Enumeration of MOLS of small order*, Mathematics of Computation **85** (2016), 799–824, [DOI](https://doi.org/10.1090/MCOM/3010). The authors supply and describe the full maximal/nonmaximal species lists on the [catalogue page](https://users.monash.edu.au/~iwanless/data/MOLS/). This work takes the published species classification as an external theorem; validating all ten OA column pair projections for every data row group is not a new proof of species completeness.

T. S. Tomar, *Subplanes of order 3 and maximal arcs in projective planes of order 12*, [v1 preprint](https://hexagonmath.org/2611.00389v1), Definitions in §3, Lemma 7.5 and Theorem 7.6; see also the [versioned archive](https://doi.org/10.5281/zenodo.23609618). Tomar already uses the same species catalogue for the actual-plane exclusion with all thirteen auxiliaries and stronger geometric symmetry. Here the finite negative conclusion is local and applies prior to an embedding into a plane, using only one split auxiliary and three other compatible candidate lines, and excludes even pairwise-intersecting relaxed masks. No independent claim of absolute bibliographic priority is made.
