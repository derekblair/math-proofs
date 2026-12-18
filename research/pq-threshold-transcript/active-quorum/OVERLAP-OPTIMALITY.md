# The 6,592-byte active header is optimal even with overlapping holders

This is an exact *restricted-wrapper* optimum extending PROOF.md. We
keep the same opaque authenticated domain channel, the same
Reed–Solomon/syndrome construction and per-group ML-KEM ciphertexts.
The parameters are n=24 administrative domains, f=3 faulty/statically
exposed domains, a=5 missing domains, and no extra group-opening
rights. Per-component key replication and all overlaps are allowed,
but not other codecs or key-distribution mechanisms.

For privacy, any three domains must hit fewer than t holder
groups. For recovery, the union of any d=m−t+1 group holder sets
must contain at least 12 domains, since 2f+a=11. These are necessary
and sufficient in their respective ideal-symbol models. In
particular t≥4: one representative from each of any three
distinct groups hits those three, preventing t≤3. Fewer than
four groups cannot work.

**If t=4, no domain can belong to two groups.** Such a domain and
representatives of two distinct further groups hit at least four
groups with at most three domains. All holder sets must therefore
be disjoint. The maximum union of the d smallest group sizes
in 24 domains is 6, 9, 12 at m=4,5,6, respectively. Thus m=4,5
fail and six equal groups of four work.

**If m=t=5**, every group has size at least 12, requiring at least
60 incidences in 24 domains. If some domain is in three or more
groups, it and at most two other domains hit all five, violating
privacy. Hence at most 48 incidences are possible, a contradiction.

**If m=t=6**, every group again has size at least 12. One domain
hits at least three, by averaging. Among the at most three groups
left, another domain hits at least half rounded up; at most one
group then remains. A third domain finishes, violating privacy.

**If m=6,t=5**, no domain can hit three groups, since two additional
representatives would hit at least five. Also no two observed
two-element membership sets can be disjoint: their two domains
and a representative of one further group would hit five.
The family of two-element memberships is thus either a star
(all pairs share one endpoint), or contained in a triangle.
To see this, if two pairs share a common endpoint, a pair avoiding
it must contain both other endpoints, and every pair meeting all
three is one of those three edges. Empty and one-edge families
also fit the star case.

In the star case, the five noncentral holder groups are disjoint,
so the sum of the two smallest sizes is at most nine. In the
triangle case, the other three groups are all disjoint from each
other and from the triangle group's joint holder set. That joint
set has size at least twelve by the required pair-union bound.
The three outside groups would require at least eighteen more
domains: add the three constraints that each pair union has size
at least twelve, so twice the sum of the sizes is at least 36.
Both cases contradict the available 24 domains.

Thus only t=4 is feasible at m=6. It has 6 component ciphertexts
and two 32-byte sketch slots, for 6,592 bytes. At m≥7 the bare
component ciphertexts alone use ≥7*1,088=7,616 bytes even before
the sketch. This proves optimality of 6,592 in this wrapper,
including arbitrary overlaps and repeated groups. It does not
assert optimality for all cryptographic constructions, nor
change ML-KEM or establish production security.

## The same optimum throughout a parameter interval

Let f≥3 and n≥f+3. Put B=2f+a+1. If
`2n/(f+2) < B ≤ mass(3,n,f+3)`,
where `mass(d,n,m)` is the balanced d-smallest total in PROOF.md,
then the optimum is exactly m=f+3, t=f+1, with no overlapping
holders at that optimum. Its header uses (f+3) ciphertexts and
two sketch fields. All ML-KEM ciphertext sizes exceed the total
64-byte sketch, so more than f+3 ciphertexts cannot improve bytes.

The common arguments above extend as follows. For t=f+1 any
overlap adds a second touched group to one domain; f−1 additional
representatives bring the count to f+1, so groups are disjoint.
At m=f+2, t=f+2, a domain of membership three would let f−1 more
finish, so max membership two contradicts (f+2)B>2n. At m=f+3,
t=f+2, a membership of three or two disjoint pairs lets the f
domains touch f+2 groups. Thus all nontrivial membership pairs
again form a star or triangle. In the star, f+2 disjoint leaves
cannot all have pair unions at least B; summing the constraints
would consume at least (f+2)B/2>n domains. In the triangle, f
outside groups are disjoint and consume at least fB/2, and the
triangle consumes at least B. For t=m=f+3 at f=3, the previous
greedy argument only needs B>n/3: among six sets some point hits
at least three, and if three remain some point hits at least two.

For t=m=f+3 and f≥4, form the intersection graph on the holder
sets. Three pairwise disjoint intersection edges give three
representatives that hit six groups, plus one per remaining
group: at most f domains total, violating privacy. Hence a
maximum matching has size at most two. Its at most four endpoints
meet every intersecting pair, so there are at least f−1
pairwise-disjoint groups. They would require (f−1)B>n domains,
since 2(f−1)≥f+2. This excludes the last potential higher t.
