# Power-of-two cycles in two families of 21-sheeted voltage lifts

**Result.** Every regular voltage lift of either the complete bipartite graph K₃,₃ or the three-dimensional cube Q₃ with voltage group (C_7\rtimes C_3) contains a simple cycle of length 4, 8, or 16. This includes disconnected lifts. It is an exact finite computation about two structured families, not a resolution of Erdős–Gyárfás, a priority claim, or a Lean verification of the enumeration.

The initial group/base choice came from an interactive Gemini 4 Neon xhigh research suggestion; the implementations and proof of coverage are independent of the model's argument.

## Why this checks all lifts

Represent a group element by an affine permutation (x\mapsto 2^b x+a\pmod 7), with (a\in\{0,\ldots,6\}), (b\in\{0,1,2\}). The identity is ((0,0)), and multiplication is composition. An oriented base edge (uv) with label (g) gives one lifted edge ((u,h)(v,hg)) per sheet (h). The reverse label is (g^{-1}).

For a spanning tree, give its root a group element (h_u=1) and propagate vertex values by (h_v=h_ug) on each oriented tree edge reached from the root. In coordinates ((u,x)\mapsto(u,xh_u^{-1})), its new label is (h_u g h_v^{-1}=1); this is just a relabeling of the lifted vertices. The non-tree edge labels range independently over all 21 elements. There are 4 non-tree edges in K₃,₃ and 5 in Q₃, giving (21^4=194481) and (21^5=4084101) assignments. Counts are assignments in a fixed gauge, not counts of isomorphism classes.

A simple cycle has some least base-vertex index among its lifted vertices. Left multiplication on all sheets is an automorphism, even for disconnected lifts, and moves any given cycle vertex over this index to sheet 1. It thus suffices to start from each base index in sheet 1, forbidding smaller projected indices. Depth-first traversal checks actual lifted-vertex repetition and the final closing edge; it does not require the projected walk itself to be simple.

The standalone checker derives the group table by composing explicit maps, uses another spanning tree and opposite orientation, materializes the lifted graph, and independently tests cycles up to length 16.

| Base | first length 4 | first length 8 | first length 16 | none of 4,8,16 |
| --- | ---: | ---: | ---: | ---: |
| K₃,₃ | 70,981 | 104,828 | 18,672 | 0 |
| Q₃ | 1,036,481 | 1,850,452 | 1,197,168 | 0 |

## Replay

```sh
c++ -Wall -Wextra -O3 -std=c++17 scan.cpp -o scan
c++ -Wall -Wextra -O3 -std=c++17 check.cpp -o check
./scan 6
./scan 8
./check 6
./check 8
```

`scan` prints the counts by increasing dyadic length and then any residual count. The optional final arguments are a half-open assignment range. `check` checks only 4, 8, and 16 and exits nonzero if any assignment survives them. The method does not exclude lifts over other groups/bases or irregular covers.

Background: [Tucker, Generating all graph coverings by permutation voltage assignments](https://www.sciencedirect.com/science/article/pii/0012365X77901315); [Ducoffe and Dumitru, Towards a more structured search for Erdős–Gyárfás counter-examples](https://arxiv.org/abs/2609.28594). These references are for the construction and the broader conjecture, not for the counts reported here.
