# Sparse triangle counting from a single dense induced-C6 query

A linear-size compressed transformation makes exact sparse triangle counting
equivalent, up to the upper-bound exponent, to exact induced C6 counting in
an almost complete bipartite graph. No cover finding is involved.

Start with an arbitrary simple graph X. Build a bipartite host with a left
row for every edge uv of X and a right column for every vertex. In row uv
every column **except** u and v is adjacent. The compressed description is
one universal base (k=1) and two edits per row (d=2), with residual pair
shadow exactly X. For a graph on n right vertices the host has exact cross
density 1-2/n when at least one row exists. Counting uses this compressed
input; writing the explicit dense edge list would not be linear.

For three distinct columns x,y,z, an induced C6 on these columns is the
complement of a permutation matrix on the chosen 3-by-3 rectangle. Once
the columns are ordered, select three rows in order, each of which misses
exactly its corresponding column and sees both others. The number of choices
for the row of x is d(x)-a(x,y)-a(x,z); similarly for y,z. The row choices
are automatically distinct because their single missing columns differ.
Therefore the number B of shore-preserving labelled embeddings equals

    sum_{x,y,z distinct} (d(x)-a(x,y)-a(x,z))
                          (d(y)-a(y,x)-a(y,z))
                          (d(z)-a(z,x)-a(z,y)).

Here a is X's zero/one adjacency and d its degree. Expand all 27 terms.
Exactly two terms contain all three distinct adjacency pairs (the two
cyclic choices), each with coefficient -1. Each sums to 6 times the number
T of unoriented triangles in X. All other terms use at most two adjacency
pairs; repeated binary factors collapse. Their signed aggregate C is
computed without triangle enumeration:

- Zero pairs: use the distinct ordered triple formula
  (sum d)^3-3(sum d)(sum d^2)+2 sum d^3.
- One pair: enumerate its oriented edges and multiply the two unary factors
  by the remaining unary sum less the weights of the pair's two endpoints.
- Two pairs: for each common center, multiply its two incident weighted
  neighbor sums and subtract the equal-outer-endpoint weighted sum.

Each of the 25 remaining terms costs O(n+m) arithmetic operations with
O(log(n+m)) bits per value. Thus T=(C-B)/12. For a cycle oracle counting
unlabelled induced copies, use B=6 times its count. This is a single-call
linear-time deterministic arithmetic reduction, not an unconditional lower
bound. It shows that improving exact sparse triangle counting is necessary
for any universally faster exact compressed dense model algorithm that
beats the sparse triangle benchmark on these instances. It does not imply
the corresponding barrier for noninduced C6 in the dense model.

The upper bound is given by the separate signed sparse-shadow three-column
theorem, Õ(n+m^1.5) combinatorially or Õ(n+m^(2w/(w+1))) with the weighted
triangle backend. The previously known sparse base-zero reduction is by
ordinary edge subdivision (e.g. ITCS 2020,
https://doi.org/10.4230/LIPIcs.ITCS.2020.38). The dense base-one argument
uses the exact induced-complement count and corrections instead. The
compressed model is essential and publication priority is not asserted.

Run python3 reduction.py. All simple graphs through n=4 use independent
literal ordered dense-host embeddings and independent ordinary triangle
counts. The additional 60 instances use literal 3-by-3 submatrices rather
than the product identity to count induced C6.
