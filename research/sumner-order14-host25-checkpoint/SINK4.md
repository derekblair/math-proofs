# Four-center sink windmills with zero spokes

Let four centers c₁,…,c₄ all point to a common sink p. Give center i exactly s_i≥0 additional private out-leaves, and no other tree edges. Put S=Σs_i. If S≥4, this n=S+5 vertex oriented tree occurs in every tournament of order N=2n−3=2S+7. There is no priority or optimality claim. All n=14 cases have S=9 and opposite leaf-parent degree zero.

## At least two positive spokes

Put D=S+3 and let H be the vertices of host outdegree at least D, h=|H|, X its complement, m=|X|. Averaging outdegree in X gives m≤2D−1 and h≥2. We find a target p with four selected predecessors, at least two high and with all low centers (if any) of degree at least D−1 when only two high centers are available.

- h=2: X has size 2D−1, is regular of degree D−1, and H→X. Take any p in X, both high vertices and two of its X predecessors.
- h=3: m=2D−2. The budget of X→H arcs is at most m(D−1)−binom(m,2)=m/2, so some p in X has all three high predecessors. It has a low predecessor: its total outdegree ≤D−1, while all m−1 other low vertices could not be its successors because m−1>D−1.
- h=4: m=2D−3. The same subtraction of the low outgoing budget gives H→X average (h+2)/2=3 (per X vertex), so some p has at least three high predecessors. When a low predecessor is needed, m−1>D−1 holds as above.
- h≥5 and X nonempty: the same average (h+2)/2 is at least 3.5, so some p has at least four high predecessors.
- X empty: all vertices are high; the ordinary whole-host average indegree supplies four predecessors.

If two given demands are positive, assign both to high centers. If three demands are positive, assign them to high centers unless h=2, in which case the extra low center has degree D−1. The all-positive case already follows from the no-tail heterogeneous windmill theorem with the stronger bound 2n−4; it does not require seating four centers from the above regimes.

For any nonempty set of k positive centers with total demand b, candidate leaves are the union of their successors after deleting p and all other selected centers. If this union has at most b−1 vertices, the corresponding outdegree sum is at most
```
k(b−1)+binom(k,2)+k(4−k)+k = k(b+3−(k−1)/2).
```
When exactly two centers are positive, the sum is at least kD. For k=1 the failure upper is at most S+2<D, and for k=2 it is 2S+5<2D. When exactly three centers are positive, the sum is at least kD−1. The three failure bounds are at most S+1 for k=1, at most 2S+3 for k=2, and exactly 3S+6 for k=3, all strictly below the corresponding lower bounds. Therefore each set of positive centers meets Hall for the leaf demands. To see this for individual slots, clone each center as many times as its demand and let each copy share that center's pool. No subset of copies uses more than the total demand of the represented centers. A matching gives distinct private leaves.

## One positive spoke of total S

Choose a maximum-outdegree vertex c in the host. If d⁺(c)≥S+4, it has at least eight successors. At most seven vertices in any tournament can have indegree below four (average indegree in the induced set of such vertices). Therefore some p∈N⁺(c) has indegree at least four. Pick three of its other predecessors as the zero-spoke centers. Deleting p and those three leaves at least S successors of c, giving its leaves.

Otherwise its maximum outdegree is S+3=D, the whole-host average, so the tournament is regular. There are z∈N⁻(c) and p∈N⁺(c) with z→p: if every successor of c beat every predecessor of c, every successor would already have all its D outgoing edges across that cut, leaving no possible arc between two successors. Choose z as one of the zero-spoke centers and two other predecessors of p besides c and z as the other two. Since z is not a successor of c, only p and at most those other two zero centers consume positions in N⁺(c), leaving at least D−3=S positions. This completes all cases.

## Literal order-fourteen scope

The exact checker enumerates sorted quadruples with sum nine, constructs each oriented tree, verifies maximum eligible degree zero, checks distinct packed orientation/reversal keys, and confirms that both previously 26-certified low-branch holdouts with demands (0,0,4,5) and (0,3,3,3) are included. The theorem applies to every listed orientation at 25; some already had direct 25 certificates, so do not add the full count blindly to another census.
