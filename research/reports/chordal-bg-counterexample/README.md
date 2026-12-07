# A counterexample to the chordal Barcalkin–German problem

December 7, 2026. Full negative answer to Problem 1.6 of Ron Aharoni and Tibor Szabó, *Vizing's conjecture for chordal graphs*, Discrete Mathematics 309 (2009), 1766–1768, DOI [10.1016/j.disc.2008.02.025](https://doi.org/10.1016/j.disc.2008.02.025), author [PDF](https://page.mi.fu-berlin.de/szabo/PDF/vizing.pdf). The question asks whether every chordal graph has the B-G property: a spanning supergraph preserving the domination number whose clique cover number equals that domination number. This problem was still described as unsettled by Zahraa Harnaker's [2022 UCT thesis, p. 38](https://open.uct.ac.za/items/5cde3723-1c47-4ba6-a2ae-13a20276c012). The answer is **no**. The 15-vertex counterexample is fully kernel-verified in Lean; novelty and external peer review remain pending. This is not a counterexample to Vizing's Cartesian-product conjecture.

## Counterexample and elementary proof

Let L={0,1,2,3,4} be five independent vertices. Let C consist of a vertex c_P for each unordered two-element subset P of L (10 centers). Make C a clique, and join c_P to exactly the two members of P among L. This is a split graph, hence chordal: any nonempty induced subgraph with a leaf-side vertex has that vertex simplicial (all neighbors lie in the clique), and an induced subgraph entirely in C is complete. In particular every induced cycle of length at least four would contradict the existence of a simplicial vertex in its vertex set.

The domination number is 3. Each vertex dominates at most two members of L, so two vertices cannot dominate all five. Centers c_{01},c_{23} and leaf 4 dominate the whole graph.

Suppose a spanning supergraph H of G has a cover by three cliques. Assign each vertex one of the three clique labels containing it, allowing unused labels. All vertices of the same label are adjacent in H unless identical. There are two cases according to the labels on the five leaves:

1. At most two labels occur on L. At least three leaves have the same label. Choose three such leaves S and a leaf x in S. The center c_{L\S} dominates all centers and the other two leaves. The vertex x is in the same H-clique as all of S, so {c_{L\S},x} dominates H.
2. All three labels occur on L. Choose three leaves S with distinct labels. The center c_{L\S} has some label, which agrees with that of exactly one x in S. The two centers c_{L\S} and c_{S\{x}} dominate in G every vertex except x. In H the first center and x belong to the same clique, so the two centers dominate all vertices.

Thus every spanning supergraph having a clique cover of size at most 3 has domination number at most 2. No such graph preserves gamma(G)=3. This establishes the negative answer.

## Infinite family and exact clique-completion gap

For any k>=3 and r>=2, set n=(k-1)r+1. Let L be an independent n-set and C a clique with one center c_P for every r-subset P of L, each center adjacent to precisely P among the leaves. Denote the graph S_{k,r}. It is connected and split, hence chordal. Every vertex dominates at most r leaves, so gamma(S_{k,r})>=k; k centers can cover all leaves and dominate the clique, giving equality.

We can characterize exactly which spanning supergraphs H preserve gamma=k:
- no new center-to-leaf adjacency may be added;
- the graph H[L] induced by the leaves may have maximum degree at most r-1.

Necessity of the first condition: if c_P gains a neighbor x outside P, it dominates r+1 leaves, and k-2 further centers cover the remaining (k-2)r leaves; these k-1 centers dominate all of H. Necessity of the second: if some leaf dominates at least r+1 leaves in H[L], choose it and at most k-2 centers covering all remaining leaves (choose at least one center to cover C), again obtaining a dominating set of size at most k-1. Conversely if neither violation occurs then every vertex still dominates at most r leaves, and no k-1 vertices can dominate n leaves. Original k-center witness still works.

Every clique cover in a domination-preserving H requires at least k+1 cliques. Otherwise assign each leaf to one of at most k cliques: each clique has at most r leaves, so all k cliques must have nonempty leaf parts. Select one representative from each part. Since
```
n-k=(k-1)(r-1)>=r
```
we may select an r-subset P avoiding all representatives. Its center c_P cannot be in any of the k covering cliques: it is not adjacent to that clique's assigned representative. Contradiction. Conversely partition L into k groups of size at most r and add all edges within each group only; the conditions above preserve gamma, and these k leaf cliques together with C form a clique cover of k+1. Hence the minimum clique cover number over all domination-preserving supergraphs is exactly k+1.

The family supplies counterexamples at every domination number k>=3, with exact B-G completion gap 1. The published question is fully settled by the k=3,r=2 member; the unbounded family is a separate strengthening proved in writing.

## Formal and computational verification

- `ChordalBG.lean` defines the concrete finite simple graph on Fin 5 + Fin 10, its exact closed neighborhoods and the clique-cover definition from the source (the cover may overlap). It proves the domination number exactly 3, every nonempty induced vertex subset has a simplicial vertex, and for every spanning supergraph with three covering cliques there is a dominating set of size at most 2. Its final theorem `ChordalBG.complete_counterexample` is end-to-end kernel checked at Lean v4.34.1 with matching Mathlib, using ordinary `decide` only for small finite local checks, no `sorry`, custom axioms or `native_decide`. The kernel prints only standard Mathlib axioms.
- `chordal-bg-replay.cjs` independently constructs the literal 15-vertex graph and tests all 120 unordered (possibly equal) original pairs, 32,192 induced subsets of cardinality at least four, and **2,391,485 set partitions into at most three classes**, with 23,323,010 exact pair domination checks. Every partition has a dominating pair after its classes are completed to cliques.
- `incidence-subfamily-replay.cjs` explores the smaller subgraphs having the same five independent vertices and any nonempty subset of the ten possible two-leaf centers. Among those with domination number 3, all proper subfamilies admit a B-G completion; the full family is the only obstruction in that restricted census (22,719 partial assignment nodes). No claim of global minimum order.
- The proof of the infinite family is written, not fully formalized; the finite counterexample alone suffices for the original question.

## Prior-art scope and status
The original 2009 paper and 2022 thesis source statements were checked directly. Several targeted literature searches found no direct resolution of Problem 1.6. Pilipczuk, Pilipczuk and Škrekovski (2012), [DOI 10.1016/j.dam.2012.06.011](https://doi.org/10.1016/j.dam.2012.06.011), resolves different product-inequality questions involving the Barcalkin–German number; the abstract was checked, full text not yet independently reviewed. The later thesis still treats the chordal B-G question as unknown. This is a mathematically verified counterexample to the published statement; priority and independent peer review remain open. No full Vizing conjecture claim and no external submission.
