# Exact all-track payload frontier, 64 receivers

This is a follow-up to the affine isolation-track proof. It solves the payload optimization over **every positive track count r** for 64 receivers, fixed number of public shared matrix columns s∈{0,1,2,3}, and every budget b of other individually disclosed receiver keys. The scope is complete public partitions: every track contains every receiver once, each cohort incurs one 320s-byte header, and each recipient incurs one 1088−320s-byte private piece in every track. A qualifying plan has the isolation-certificate property: for every receiver and up to b other disclosed identities, some whole cohort containing that receiver excludes the disclosed identities. Public setup and receipt policies match the earlier conditional carrier. No claim about optimum over different KEMs, encoder formats, privacy when every cohort intersects an exposure, omitted receiver pieces, separate unicast, malformed registrations, or unrestricted IND-CCA.

## Two universal lower bounds including degenerate tracks

Let c_j be the number of cohorts in track j and a_j the number of nonsingleton cohorts. Let U be the number of receivers with no singleton occurrence in any track, called unprivileged. Every other receiver uses at least one actual singleton cohort, so total cohorts C is at least 64−U+Σ_j a_j.

If U=0 then C≥64+r−1. If some track has only singleton cohorts, that track costs 64, each other at least one. Otherwise every track includes at least one nonsingleton cohort and there are at least 64 singleton occurrences across the tracks, so C≥64+r. If r≤b, U must be zero, since one distinct or reused neighboring identity from every nontrivial cohort of an unprivileged target can hit every track using at most r exposed identities.

### Projection bound for arbitrary r>b≥1

Write l=r−b+1, so 2≤l≤r. If some unprivileged receiver matched any different receiver on at least l track labels, then that one other receiver hits those l tracks, and each of the at most r−l=b−1 remaining target cohorts can be hit by choosing one neighbor. This would contradict isolation. Therefore on every l-coordinate subset, rows of unprivileged receivers are injectively encoded in the relevant nonsingleton labels. For all subsets I of l tracks, ∏_{j∈I}a_j≥U.

For U>0, multiply these bounds, observing that every a_j occurs exactly C(r−1,l−1) times and C(r,l)/C(r−1,l−1)=r/l. Apply AM–GM: A=Σ a_j≥r U^(1/l). In particular C≥64−U+r U^(1/l). The function on the right is concave for U∈[0,64]; the convenient endpoint lower is min(64,r·64^(1/l)). Exact integer tables below also check directly every U. For r=b+1, the affine plane construction attains C=8r in the ranges used here; the previous general singleton-inclusive rQ theorem also proves its exactness. The case r=1,b=0 needs one cohort only.

### Stronger private-pair bound when r=b+2≥4

For each unprivileged i let a bad edge be a pair of distinct tracks on which some one other receiver matches i on both labels. Its bad-edge graph on r tracks has no two disjoint edges: these would be covered by at most two distinct other receivers, then hit the remaining r−4 nonempty target neighbor sets using at most r−4 further identities, giving a covering set of size ≤r−2=b. No outcomes of a real cryptographic system are inferred from this combinatorial argument.

A pairwise-intersecting family of simple edges either has a common vertex (a star, ≤r−1 edges) or is contained in a triangle (≤3≤r−1). Proof of the latter: take two edges meeting at v with other endpoints x,y; without a common vertex there is an edge omitting v, which must be xy, and any edge meeting vx,vy,xy must itself be one of these three. The edgeless case is included in the bound.

Thus each unprivileged i has at least C(r,2)−(r−1)=(r−1)(r−2)/2 **private coordinate pairs** for which its two labels are not simultaneously held by any other receiver. A private label pair within tracks j,l can account for at most one i, and both labels are nonsingleton; hence total count over all i, all j<l, is ≤Σ_{j<l}a_j a_l. For A=Σ a_j use Σ a_j²≥A²/r to give

    U(r−1)(r−2)/2 ≤ Σ_{j<l}a_j a_l ≤ (r−1)A²/(2r).
    A² ≥ r(r−2)U.
    C ≥ 64−U + √(r(r−2)U).

This improves the crude projection bound when tracks are only two ahead of the exposure budget. U=0 already dealt with; using endpoint concavity with U>0 yields C≥23 at (r,b)=(4,2), C≥31 at (5,3), and C≥40 at (6,4). No claim of attainability of these intermediate lower bounds.

## Exact global optimization for s=3

Cost W_s=64r(1088−320s)+320s C; for s=3 this is 8192r+960C. For b positive any r≤b has C≥64+r−1 and cannot beat 69,632 at r=1 (all singleton). For b=0 one track, one cohort costs 9,152 and any more tracks only add cost.

- b=1: r=2 affine gives 31,744. r=3 has C≥12, costs ≥36,096. r≥4 has at least 32,768 receiver-piece bytes alone.
- b=2: r=3 affine gives 47,616. r=4 has C≥23 via private pairs (or C≥16 via projection), costs ≥54,848. r=5 has C≥15, costs ≥55,360. r≥6 has at least 49,152 receiver-piece bytes alone.
- b=3: r=4 affine gives 63,488. r=5 has C≥31 via private pairs and costs ≥70,720. r=6,7 have C≥17 by projection, so costs ≥65,472 and ≥73,664. r≥8 has at least 65,536 receiver-piece bytes alone.
- b=4: r=5 attains C=40 by affine, costs 79,360. r=6 has C≥40 via private pairs and costs ≥87,552. r=7 has C≥20 (projection length 4), costs ≥76,544. r≥8 has C≥r because each track is nonempty, so costs ≥73,216. Thus the r=1 all-singleton incumbent 69,632 is exact. For any higher b, this still qualifies and all feasible schemes are a subset of those for b=4, so optimum remains 69,632. For b>63 interpret the effective budget as at most the other 63 identities.

These cases establish the unique minimizing track count at s=3 in each budget regime, not uniqueness of the partitions.

## Fewer shared columns and comparison

For each fixed complete partition design, C≤64r, so W_s−W_3=320(3−s)(64r−C)≥0. Even independent per-track s choices cannot improve over giving each track three shared columns in this **payload** objective, and equality when comparing to a global optimum requires every changed track to be all singleton. At s=3 optimum and b=0..3 the attaining r and C satisfy C<64, so any changed track raises the cost; b≥4 has an equal-cost all-singleton solution independent of s. This algebra does not permit changing actual key setup and retaining simultaneously all security properties; private columns may be required by a separate threat/setup model.

Fixed s=2: b=0 gives one cohort at 29,312; b=1 gives r=2 affine at 67,584 vs r=1 all singleton 69,632, and any r≥3 costs ≥86,016 privately. b≥2 has optimal r=1 all singleton 69,632: r=2≤b costs strictly more with C≥65, and r≥3 already too many private bytes. Fixed s=1: b=0 one cohort gives 49,472; when b≥1 the r=1 all-singleton solution gives 69,632 and r≥2 already ≥98,304 private bytes. Fixed s=0 always one track, with no sharing saving and 69,632 payload, irrespective of b (all singleton can qualify).

Hence the exact all-r minimum byte table (b=0,1,2,3,≥4):
    
    s=3:  9152   31744   47616   63488   69632
    s=2: 29312   67584   69632   69632   69632
    s=1: 49472   69632   69632   69632   69632
    s=0: 69632   69632   69632   69632   69632

[FIPS 203](https://doi.org/10.6028/NIST.FIPS.203) gives the standardized unbatched ML-KEM-768 size, 1088 bytes ×64=69,632. The payload comparison with the earlier *conditional* partial-column MLWE carrier concerns the same individual-exposure target only, not native unrestricted CCA, unchanged stock keys, setup distribution costs, compute, or practical risk. Common prefixes must actually be delivered/shared once; independent unicast repeats all prefixes, in which case these figures do not apply. Separating/frameproof families and affine planes are known, e.g. [Guo–Stinson–Trung](https://arxiv.org/abs/1406.6920); the exact weighted payload frontier uses the narrowly defined architecture and is not a claimed universal optimum or literature-priority result.

## Replay

Run set -e -o pipefail; python3 -B check.py; then Lean --stdin < GlobalTrackCosts.lean. Python exhausts small bad graphs and four-receiver partition/budget tuples including singletons, certifies the relevant integer lower bounds without float thresholds, and independently computes the exact all-track table lower/witness matches. Lean 4.27 and 4.33.1 check generic implications from each finite numerical certificate and all integer comparisons, not the full graph theorem, probability/security proof or deployment. The authorization/isolation model is synthetic; no live system tests or third-party actions.
