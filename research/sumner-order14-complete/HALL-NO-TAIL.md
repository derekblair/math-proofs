# No-tail heterogeneous Hall windmills

Fix r≥3 positive spoke demands s₁,…,s_r and S=Σs_i. Tree F has centers c_i all pointing to a common sink p, and s_i private leaves pointing outward from c_i. There is no edge out of p. Its order is n=S+r+1. Let D=S+floor((r+1)/2) and N=2D+r−2; equivalently N=2n−4 for even r and N=2n−3 for odd r.

**Theorem.** Every tournament on N vertices contains F. This statement is an upper bound for this family, not a sharpness or priority claim.

Let H consist of all vertices of outdegree ≥D, h=|H|, and X its complement, m=|X|. Averaging on X gives m≤2D−1, hence h≥r−1. If h=r−1, X has order exactly 2D−1, is regular, and all its vertices use their entire D−1 outdegree internally. Hence H→X. Choose any p in X and use all r−1 high vertices and one X predecessor of p as centers. That predecessor has degree D−1.

If h≥r and m>0, the bound m(D−1)−binom(m,2) on arcs X→H implies at least m(h+r−1)/2 arcs H→X, so some p in X has ≥r predecessors in H. Choose these as centers. If m=0, all vertices are high, and the ordinary average indegree (N−1)/2≥r guarantees such a p and centers. Here p need not have a successor, so no low outdegree or sink exception is imposed. Altogether the sum of outdegrees of any k chosen centers is ≥kD−1.

For each c_i count available outneighbors after deleting p and every other center. If a nonempty set J of k centers with total demand b had a union of at most b−1 such neighbors, its total outdegree sum would be at most
```
 k(b−1)+binom(k,2)+k(r−k)+k
 = k(b+r−1−(k−1)/2).
```
With ε=floor((r+1)/2)−(r−1)/2 in {1/2,1}, the lower bound kD−1 exceeds that upper bound by at least
```
 k(ε+S−b−(r−k)/2)−1 ≥ k(1+r−k)/2−1 ≥ r/2−1>0,
```
because every missing spoke demand is at least one and k(1+r−k)−r=(k−1)(r−k)≥0. Thus all subsets meet Hall, including singletons and the entire set. Give each center as many copies as its spoke demand, with identical lists; the subset inequalities for centers imply Hall for every subset of copies. A matching gives distinct private leaves and a literal embedding.

The final order-14 residual corresponds to r=4, S=9, demands (2,2,2,3). Thus D=11, N=24, giving a two-seat margin even below the required host. The last-nine checker tests the literal oriented edge structure and all arithmetic implications over a bounded exact grid, not as a substitute for this proof.
