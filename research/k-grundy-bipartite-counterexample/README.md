# A bipartite counterexample to the k-Z-Grundy / k-forcing equality

**Status:** explicit hand certificate, finite census; independent review and Lean pending. This is a restricted strengthening, not a new resolution of the unrestricted conjecture.

Herrman and Smith, *Extending Grundy domination to k-Grundy domination*, arXiv:2212.09861v1 (2022), Conjecture 3.2, asks whether gamma_Z,k(G)=|G|−F_k(G), with k at most the minimum degree. A k-Z sequence consists of distinct selected vertices, each having an open-neighbor witness w with fewer than k earlier selected vertices in N[w]. A k-forcing seed colors vertices blue and a blue vertex with at most k white neighbors may color all those neighbors blue.

## Eight-vertex graph

Let G have bipartition {0,1,2} and {3,4,5,6,7}, with edges 04,05,06,07,13,15,16,17,23,24. It is connected with minimum degree 2, and

    gamma_Z,2(G) = 7 > 6 = 8−F_2(G).

The sequence (6,5,4,3,2,1,0) has witnesses (0,0,2,2,3,7,7) with respective earlier closed-neighborhood counts (0,1,0,1,1,0,1), all below 2. Length 8 is impossible: immediately before selecting the last vertex u, every neighbor w has at least two vertices of N[w] other than u already selected, because deg(w)≥2. Hence gamma_Z,2=7 exactly.

Seeds {2,5} force all vertices: 2 forces 3,4; 5 forces 0,1; 0 can then force 6,7. No singleton works. From 0 or 1 no move is available (degree 4). Starting at 2,3 or 4, closure is exactly {0,1,2,3,4}, leaving hubs 0,1 with three white neighbors each. Starting at 5,6 or 7, closure consists only of that vertex and hubs 0,1, again each with three white neighbors. Thus F_2=2.

## Minimum order under the stated restrictions

The independent exact census in verify.py enumerates every labeled bipartite adjacency matrix for every fixed shore size a≤b and total order 4–8, restricting to connected graphs with minimum degree≥2. For each k=2,...,delta it computes maximum legal sequence length by subset recursion and minimum seed size by monotone forcing closure on all seed masks in increasing size. Counts of eligible graph/parameter pairs and strict inequalities:

| n | cases | strict |
|---|---:|---:|
| 4 | 1 | 0 |
| 5 | 1 | 0 |
| 6 | 36 | 0 |
| 7 | 219 | 0 |
| 8 | 8513 | 354 |

Total 8,770 comparisons; no smaller connected bipartite counterexample satisfying the degree restriction. Disconnected smaller graphs cannot be counterexamples if all their components satisfy equality, since both parameters are additive over components with the same valid k. At k=1 the equality is the established ordinary Z-Grundy/zero-forcing identity. The census is a computational certificate, not a Lean proof.

## Prior work and novelty caution

- Original conjecture: https://arxiv.org/html/2212.09861 .
- Shivam Patel already reports an unrestricted counterexample for every k≥2, using K_(k+2,k) plus one edge between vertices on its larger shore: https://mathdb.com/p/381910/equality-between-k-grundy-z-domination-and-k-forcing-number . The construction is nonbipartite and here receives explicit priority credit. We do not count the general conjecture as a new discovery.
- The live search did not find an earlier bipartite counterexample, but priority is unestablished. No contact, registry submission or claim of a full newly resolved conjecture.

Run python verify.py to reproduce all comparisons.
