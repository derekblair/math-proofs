# A sharp-in-model integer-moment bound for prescribed star axes

Let a signed (d+1)-cube have odd squares between pairs of leaf axes and even squares between a leaf axis and the center axis, with no all-positive square. Let P be its number of positive edges, N=2^d, and k the number of positive center edges. For every nonnegative integer r,

    (2r+1)(2P−dN) ≤ (d+r(r+1))N +
                        (2(2r+1)−d−r(r+1))k.

Here d counts leaf directions. Lean proves the graph interpretation and the fully frustrated signed adjacency identity for every d. The signed retained field t is an integer, so (t−r)(t−r−1)≥0 vertexwise. The retained field second moment is at most d(N−k), where the full moment follows from anticommuting sign directions, and vertical parity dictates the cancellation and nonpositivity of edges off the retained set. Taking r between the adjacent integers around sqrt(d) is a usual advantageous choice. This is not a bound for arbitrary face parity or the unrestricted Erdős #86.

The archive also contains a concrete nine-cube with 1,369 positive edges in the eight-leaf prescribed model, improving our earlier 1,367 witness. Each of its nine integer bit masks lists the positive edges incident at each vertex in that direction. Lean kernel verification checks bidirectional symmetry, all face parities and absence of all-positive squares via exact bit operations, and the edge count. The spin input gives an independent way to reconstruct the witness. No exact nine-cube extremal claim is made. 

## Fully verified nine-cube interval

The exact upper proof `CubeExtension.star_nine_upper_1372` splits the second moment by vertex parity and adds a penalty for the number of removed neighbors. For one parity side there are at most 8 times as many incidences to removed neighbors as there are removed vertices in the other side. With the retained field t and removed-neighbor count q, the useful integer inequality is 6t≤t²+8+q: when q=0, t is even and (t−2)(t−4)≥0; otherwise (t−3)²≥0. Let E be the retained signed weight of the lower layer, and k0,k1 the removed counts in the two sides. Each side gives 6E≤2048−8k_i independently. If P≥1373, the general bound forces k0+k1≤23, while the two side bounds plus the count identity force sum≥23. At equality, each k_i≤11, a contradiction. Thus the interval for the stated model is **1369–1372**. The upper proof and lower bit-mask witness both replay via the ordinary Lean kernel, without the native evaluator. No exact optimum for Q9 is claimed.
