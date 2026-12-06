# Heterogeneous oriented windmills are `2n−4`- or `2n−3`-unavoidable

For integers r≥3 and positive spoke counts s₁,…,s_r, define an oriented tree on n=S+r+2 vertices, where S=Σs_i. It has a common target p, a leaf x with p→x, centers c_i→p, and precisely s_i private leaves with arcs out of c_i. The leaf sets are disjoint. The dual result follows by reversing every arc.

**Theorem.** This tree appears in every tournament of order N=2n−4 for even r, and N=2n−3 for odd r. No restriction that the s_i are equal or at least floor(r/2) is needed. Neither optimality, historical novelty, nor Lean verification is claimed.

## Choose centers of large degree

Let D=S+floor((r+1)/2)+1 and N=2D+r−2. Substituting n=S+r+2 gives the claimed parity formulas. Put H={v:d⁺(v)≥D}, h=|H|, X=V\H, m=|X|. Every X vertex has total outdegree at most D−1, so averaging the internal tournament gives m≤2D−1 and h≥r−1.

If h=r−1, equality m=2D−1 forces every X vertex to have internal and total outdegree D−1. Hence all H beat all X. Choose any p∈X and use all high vertices and any one X predecessor of p for the r centers. An X successor of p can serve as x. The predecessor and successor both exist in this regular tournament. Only one chosen center is low, and its degree equals D−1.

If h≥r and m≥3, the number of arcs from X to H is at most m(D−1)−binom(m,2)=m(h−r+1)/2. Hence the number from H to X is at least m(h+r−1)/2. If at most one vertex of X has at least r predecessors in H, the latter count is at most (r−1)m+h−r+1. The lower bound exceeds it by (h−r+1)(m/2−1)>0. Thus at least two eligible targets exist and one is not a sink. Select that p and r of its H predecessors for the centers, and choose any x with p→x.

If h≥r and m≤2, failure to find such a nonsink p would bound total arcs with tails in H by (r−1)(N−1)+h, allowing the at most one sink as an exception. (If no sink exists, the stronger upper bound (r−1)N is also at most this.) But at least Dh arcs have tails in H and
```
 (D−1)h−(r−1)(N−1)
 ≥ (D−r)(N−2)−(r−1)>0 .
```
Here h≥N−2, D≥r+1 follows from S≥r, and N≥r+2. We obtain a nonsink p, r high predecessor centers, and any successor x. In every case p and x omit all centers; the sum of degrees over any k centers is at least kD−1, and no directed semicase or degree hypothesis on the host is left.

## Hall's condition for every subset, including singletons

Assign the s_i to the chosen centers in any order. For each center c_i let W_i be its out-neighbors after deleting p,x and the other centers. Consider any nonempty set J of k centers, and let b=Σ_{i∈J}s_i. If |∪_{i∈J}W_i|≤b−1, the sum of total outdegrees over J is at most
```
k(b−1)+binom(k,2)+k(r−k)+2k = k(b+r−(k−1)/2).
```
The summands allow ordinary external candidates, exactly one directed arc per internal pair of J, at most all arcs to the remaining centers, and at most all arcs to p,x. All arcs are counted once by their tail.

Let ε=D−S−(r+1)/2; then ε∈{1/2,1}. Subtracting the displayed upper bound from the minimum kD−1 shows the difference is at least
```
k(ε+(S−b)−(r−k)/2)−1
 ≥ k(1+r−k)/2−1 ≥ r/2−1>0 .
```
Indeed each demand is positive, so S−b≥r−k; and k(r+1−k)−r=(k−1)(r−k)≥0 for every k=1,…,r. This proves the contradiction uniformly including k=1 and k=r. Make s_i copies of each center in a bipartite incidence graph, assigning to every copy the neighbor pool W_i. Every subset of copies uses at most the summed demand over its represented centers, so the established condition is exactly sufficient for Hall. A matching gives all the private out-leaves and the prescribed tree embedding.

## Order-14 degree-three applications and replay

For r=3 and n=14, S=9. The seven nondecreasing positive triples are (1,1,7), (1,2,6), (1,3,5), (1,4,4), (2,2,5), (2,3,4), (3,3,3). They represent distinct classes even modulo global reversal since p is uniquely specified by degree at least three in the opposite direction of an adjacent leaf, whereas all other leaf parents have zero opposite degree. Their largest eligible degree is exactly three, and all embed at N=25. They may overlap the general directed-spine certificates; do not add them blindly to census counts.

The helper `check.js` tests literal graphs and exact doubled integer inequalities for choices of r and all small heterogeneous demand tuples, including all nonempty subsets and both center selection regimes. It is a supplement, not the proof for infinitely many n. The original equal-spoke Hall argument is contained in the earlier opposite-degree-four packet; the change here is the subsetwise degree-sum audit, avoiding a separate proper-subset estimate that demanded approximately balanced spokes.
