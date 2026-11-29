# Commuting triples of affine strip levels

**Theorem.** Consider three consecutive levels \(e=0,1,2\) of a bipartite strip, with copies of the same nonempty fiber \(X\) on each shore. At each level the first and third matching send \((e,x)\) on the left to \((e,x)\) and \((e,P_e x)\) on the right. The second matching has the bridges from \((e,x)\) on the left to \((e+1,x)\) on the right. Suppose \(P_0,P_1,P_2\) are pairwise commuting fixed-point-free permutations. Then the subgraph in these three levels contains a simple cycle of length \(4,8\), or \(16\). The bound \(16\) is sharp even for finite cyclic affine strips.

This is a local theorem with no restriction on the size or group structure of \(X\). It therefore also applies in a wrapped strip whenever the three selected levels are distinct and their displayed coordinates and bridges are valid. In the affine case \(P_e(b)=Tb+v_e\), the concrete commutation condition for levels \(i,j\) is
\[
(T-I)(v_j-v_i)=0.
\]
It suffices to check the two adjacent pairs, as their two differences add. This condition is different from imposing a finite order on \(T\).

## Proof

The permutations generate an abelian group \(G\) of permutations. Restrict all six shore-level copies of \(X\) to any orbit \(Gx_0\). Identifying it with \(G/\operatorname{Stab}(x_0)\) turns \(P_0,P_1,P_2\) into additions of nonzero elements \(a_0,a_1,a_2\) in that abelian group. There is no conclusion about or need to enumerate other orbits.

Take an adjacent pair of levels and write their translations as \(a,b\). Use the left lower level and right upper level as two rows of **anchor vertices**. A step of \(\pm a\) or \(\pm b\) within its row is a two-edge path through the opposite shore of the same level; a bridge between the two rows at the same coordinate is a single edge. If either translation has order 2, its own level already has an alternating 4-cycle. Henceforth both translations have order at least 3 (or infinite order). A run of one or two consecutive steps in one direction in its row is then simple. Two such paths with disjoint anchor vertices have disjoint intermediate vertices: each intermediate has exactly the two adjacent anchor points corresponding to that row edge.

If \(a=\pm2b\), connect two distinct anchor coordinates by one \(a\)-step below and two same-direction \(b\)-steps above, and use the two bridges at the endpoints. This is a simple 8-cycle. The same argument works when \(b=\pm2a\).

If \(a\ne\pm b,\pm2b\), take the four runs
\[
0\ \xrightarrow{a}\ a\ \xrightarrow{b,b}\ a+2b\
\xrightarrow{-a}\ 2b\ \xrightarrow{-b,-b}\ 0
\]
with a bridge between each consecutive pair, including the last and first. The lower anchor coordinates \(0,a,a+2b,2b\) are distinct because \(a\ne0\), \(2b\ne0\), and \(a\ne\pm2b\). The two upper runs have anchor sets \(a+\{0,b,2b\}\) and \(\{0,b,2b\}\), which are internally distinct and disjoint because \(a\notin\{0,\pm b,\pm2b\}\). Thus all anchor and intermediate vertices are simple. The length is \(2(1+2+1+2)+4=16\).

If neither adjacent pair has yielded a cycle, each pair agrees up to a sign. All three translations are then signs of a single generator. Normalize its level-0 sign to positive, leaving four cases. The four listed 16-letter words in the companion checker are closed and simple over the integer fiber. All their fiber coordinates have pairwise distance at most 3, so they stay simple modulo any order at least 4, including finite orders. Order 2 has the alternating 4-cycle; order 3 has the listed 8-letter words. The explicit words, including closure, simplicity and the span, are checked by Lean kernel reduction separately from the Python evaluator.

For sharpness take both coordinates modulo 17, use translation \(+1\) at every fiber level, and use the usual untwisted bridges. Translations in both coordinates move any given left vertex to the origin, and any cycle has a left vertex. The independent Python search checks all simple 4- and 8-step candidates through that origin and finds none. It also checks 288 directed 16-cycle traversals rooted there (each cycle counted in both orientations). The graph is simple.

## Why two levels cannot suffice

Already with the same translation \(+1\) on the cyclic fiber of order \(m\ge17\), the induced subgraph on two consecutive unwrapped levels is a circular ladder. Its two rails have every edge subdivided once and the rungs are the bridges. A cycle of length at most 32 uses at most 16 rail steps, so it misses an intercolumn gap and is in a linear ladder after cutting that gap. Every simple cycle in a linear ladder has two endpoint rungs and one interval in each rail. Indeed across every gap between its first and last columns, the cycle crosses the corresponding cut a positive even number of times, so both available rail edges at that gap are present. Interior rungs would then give excess degree. Its length in the subdivided graph is \(4s+2\), where \(s\ge1\) is the number of rail steps in each interval, and is never a power of two. Thus no length \(4,8,16,32\) can be forced on only two levels.

## Replay and limits

Run **python3 check_commuting_strip.py** with the standard library, and **lean CommutingStripWords.lean** with the existing Lean 4.27/Mathlib pin. Lean checks the four small signed-generator cases, not the full quotient argument or the torus enumeration. The noncommuting affine strip case and the unrestricted Erdős–Gyárfás conjecture remain open.
