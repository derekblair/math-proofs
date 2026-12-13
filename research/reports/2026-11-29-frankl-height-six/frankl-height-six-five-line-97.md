# Five rank-two lines cannot cover 97% at height six

Let G be an intersection-closed family on n ≥ 64,000,000 labels, containing ∅ but not U, of inclusion rank at most five. Suppose each label occurs in at least half the members of G. Then five distinct rank-two closed sets with closed constituent singletons have union strictly below 97n/100. Exterior singleton closures need not be closed. This is a restricted theorem, not the complete height-six Frankl conjecture.

## Reductions

Suppose U₀, the union of the five lines, has u≥0.97n labels. Write d=n−u≤0.03n and |G|=2t. The [four-line theorem](frankl-height-six-four-line-94.md) gives each kᵢ=|Hᵢ|>0.03n, hence kᵢ−1≥n/34. As in that proof, t≤2.5n², each line has frequency gᵢ≥(1−1/(kᵢ−1))t, and every pair of distinct marked labels appears together in at least u−1 members, by the avoiding singletons. Write ε=170t/n, so Σgᵢ≥5t−ε. Let R be the number of members containing no full marked line and L the number containing exactly one. The singleton members imply R≥u+1.

Any pair without a rank-three closure, called a missing pair, has at most 0.94n+2 joint containers, by rank at least four. Its neither-line class has size at most J+68t/n≤171n. For an exclusive cross pair at least 0.029n of the joint occurrences must come from outside the joint class. If the lines meet, they all come from the neither-line class and are disjoint for different cross pairs, impossible. For disjoint lines, the [opposite-support injection and averaging](frankl-height-six-four-line-94.md#setup-and-a-missing-pair) give the product of support sizes at most 171n and the product of nonsupport sizes below 5897. One direction therefore supports at least half the corresponding line, and the reverse support and residual averaging costs are at most 2(171n)/(0.03n)=11,400. For every point on the forward side this leaves more than 0.028n pure containers on the opposite line. These fibers are disjoint, so
```
t > (0.028)(0.03)n²/2 > n²/2500.
```

Let Z count the full marked lines in a member, and put H=Σ(Z−2) over members with Z≥3. Counting line incidences gives
```
Σgᵢ = 4t−2R−L+H,   t+2R+L≤H+ε.
```
A noncoplanar triple has at most n joint containers. Once there are no missing pairs, any member containing a full marked line and a new point of another line must contain the other line, by intersecting with their rank-three join. More precisely, its trace on U₀ is exactly the union of the full marked lines it contains. Thus a noncoplanar triple has at most d+3 joint containers in this situation. Its closure has rank at least four; strict excesses are disjoint, with at most two strict containers enlarging its marked trace (each would have to add one of the at most two unused lines); all other excesses are exterior. Similarly a rank-at-least-four closure containing four marked lines has at most d+2 joint containers.

## No coplanar triple, or exactly one

For any z≥3, z−2≤binom(z,3). With no coplanar triple, H≤10n, so t<11n. This excludes missing pairs. The refined H≤10(d+3) and ε<1870 now contradict 2R≥1.94n+2.

If exactly one triple is coplanar, let P be its plane and p=g(P). Then H≤p+9n and the [plane marginal cap](frankl-height-six-crowded-plane.md) gives t≤(2t+5n)/3+9n+ε, hence t<33n. Again there are no missing pairs. Choose y of a fourth line outside P. A P-container with y contains the whole fourth line by its join with any of the three inside P. The resulting rank-at-least-four closure has at most d+2 containers, so g(y)≤2t−p+d+2 gives p≤t+d+2. Therefore H≤p+9(d+3)≤t+10d+29, and 2R≤10d+29+ε is impossible.

## Exactly two coplanar triples, with no plane containing four lines

Distinct coplanar triples share at most one index (two common marked lines determine a rank-three plane). With five labels they must share one and cover all five; a third such triple would intersect at least one of them in two indices. Their planes P,Q meet at the shared line, and p+q≥t−8n−ε follows from H≤p+q+8n. Containers of both have rank at least four and number at most n. Let M=P∪Q, E=U−M and e=|E|≤d. A pure container of either plane is fixed on M, since its intersection with the other plane is exactly their shared line. The class outside both has size at most t+9n+ε. Each y∈E lies in at least t−2n members there, since a container of one plane with y has closure of rank at least four. Any one to four exterior labels have at least t−35n−3ε common such containers.

If t≥150n this lower bound exceeds both n and (2t+5n)/3. If E is nonempty, greedily adjoining exterior labels produces a rank-at-most-three closed W containing E and achieving that lower bound; the marginal cap forces rank at most two. Its traces on E number at most e+2, since proper nonempty subsets of W are pairwise disjoint. This bounds each pure class by e+2. If E is empty, the same bound holds because a pure member is determined by its trace on M alone. But the total pure count is at least p+q−2n≥t−10n−ε, which is larger than 2(e+2). Hence t<150n, excluding missing pairs.

Let S count the two pure classes in total. If E is empty, S≤2. Otherwise for a fixed y in E, each pure plane has at most e containers of y (the subfiber intersection has rank at least four and includes y; disjoint strict excesses then lie in E−{y}). So g(y)≤2t−S+2e, yielding S≤t+2e. The incidence bound improves to H≤S+8(d+3): for Z=3 one charges a pure coplanar triple or a noncoplanar one, and for Z≥4 there are enough noncoplanar triples to pay Z−2. Therefore 2R≤2e+8(d+3)+ε, impossible.

## Exactly four coplanar lines

If all five are coplanar, the crowded-plane theorem already excludes their union since all sizes exceed n/48. Otherwise let P be the plane of four, and Qᵢ any existing pair planes between the fifth line and the four in P. The Qᵢ are distinct (two different lines of P determine P). Any two listed planes share a marked line and their joint containers have all five lines.

Let p=g(P). A no-plane member with more than one line contains a missing pair and there are at most 4n such members. A pure Qᵢ container has two lines; a P-container has four, or five if it also contains the last line. The last case is covered by some Qᵢ, unless none exists, when the full five-line joint class has size at most n. Thus
```
Σgᵢ≤2t+3p+Σqᵢ+16n,
p+Σqᵢ≥(5/3−170/n)t−(58/3)n≥t−20n.
```
The plane-container union has size at least t−30n, after subtracting the ten possible overlaps. Set M to the union of these planes and E=U−M, e≤d. If E is nonempty, each exterior label is in at least t−5n members outside the plane classes, and any one to four have at least t−110n common there. For t≥400n this beats both n and the rank-three cap. As above, a rank-at-most-two W contains E, every pure plane class has trace fixed on M and size at most e+2. For empty E this bound is automatic. Yet some pure class has size at least (t−40n)/5, since at most 10n members are in several plane classes. This contradicts t≥400n.

Again this linear regime excludes missing pairs. Let S_P be the pure P class size, S_Q the total pure Qᵢ count, and J the all-five-line class. Then J≤e+1, and
```
Σgᵢ=2t−R+3S_P+S_Q+4J.
```
If E is empty, S_P+S_Q≤5, J≤1, and 3t+R≤19+ε, impossible. Otherwise a fixed y∈E is in at most e members of each pure class, giving S_P+S_Q≤t+5e. Consequently R+2S_Q≤15e+4J+ε≤19e+4+ε, impossible from R≥0.97n+1, e≤0.03n, and ε<68000.

These cases exhaust the coplanar-triple arrangements. The written proof was independently audited. Lean checks the decisive rational margins, not the set-family combinatorics. The replay checks 26 admissible triple patterns, 832 incidence cases, 1,475 eligible closed families, 1,501 tuple capacities, 2,310 pure subfibers, 48 rank-two trace fixtures, and 50,000 exact margins. No priority claim.
