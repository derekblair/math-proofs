# Mixed five-core fork: the optional incoming subdivision bundle

This closes all 32 labeled capped signatures with the extra incoming subdivision bundle in the preceding five-fork reduction. It does not treat the 48 optional-outgoing signatures.

Write b,d→c→w→a for the core, with y,z>0 original outgoing leaves at b,d and x,r>0 incoming leaves at a,w respectively. Let t=y+z, X=x+r, n=X+t+5, M=2n−2. The proof below holds for arbitrary positive multiplicities.

## Two vertices of high indegree

If a host vertex has indegree at least max(2(t+r)+6,n−1), place a there. The rest, after deleting a and its x leaves, is a tree of order t+r+4 with at most four internal vertices. Its Sumner capacity suffices to embed it within the in-neighborhood. The threshold n−1 reserves x further seats for a's original leaves.

Suppose the tree is missing. Some indegree is at least n−1 by averaging, so this pivot exclusion forces maximum indegree at most 2(t+r)+5. Consequently every outdegree is at least 2x+2. A vertex with indegree at least max(2t+4,r+t+3) can instead serve as w: inside its predecessors embed the c,b,d three-core caterpillar of order t+3 by Reid–Wormald, then place w's r leaves there; in its successors embed the in-star of x leaves centered at a, whose capacity is 2x. These two jobs are disjoint.

Thus maximum indegree is at most max(2t+3,r+t+2). Since the mean X+t+7/2 already exceeds r+t+2, avoidance implies the upper bound 2t+3. Let A be the set of vertices with indegree at least n−1=X+t+4. Average indegree exceeds the allowed low bound X+t+3 by 1/2. If the high upper bound 2t+3 did not exceed the low bound the degree sum would be impossible; otherwise the exact degree-sum inequality gives

    |A| >= M/(2(t−X)) = (X+t+4)/(t−X) > 1.

Hence take two vertices in A and label their directed arc w→a.

## The source arms

Relabel the two sources so y≥z. The source b pivot, embedding its proper four-core remainder as in the earlier packet, gives maximum outdegree ≤2X+2z+5 in an avoiding host. Therefore the set H of vertices with outdegree≥t+3 has size at least n−1:

    |H| >= M(X+3/2)/(2X+z−y+3) >= M/2.

Choose c from N⁻(w)\{a} with at least two predecessors in H\{a}. A candidate not in H has ≥2 by contradiction (otherwise it dominates at least |H\{a}|−1≥t+3 vertices). Inside H\{a} there are at most three vertices with fewer than two induced predecessors by averaging. The candidate set has size at least n−2, so a suitable c exists. Take b,d to be two such predecessors; neither can be w since c→w, or a by construction.

As before, b,d each have at least t−1 exterior successors, with at least one having ≥t because their mutual arc cannot be outgoing at both. Place their t leaves by Hall. Both w and a have at least n−1−4=x+r+t exterior predecessors. After the t outgoing leaves, choose r predecessors for w, then x for a. This proves the desired embedding.

This analytic proof makes no new computer, Lean, or priority claim; it shrinks the earlier exact ledger from 80 to 48 not-yet-closed capped signatures.
