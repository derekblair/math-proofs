# Fifteen flips force at least sixteen nine-site directions with at most two pairs

This sharpens the short-direction reduction in the fifteen-flip branch at half-distance 160 of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is not a branch closure or a Lean proof.

After eliminating all sides through eight, the 25-site affine evaluation code has binary dimension nine, minimum weight at least nine, and the constant word. The moment and dual integrality check gives eleven possible complementary weight distributions on 9, 10, 11 and 12, all with a weight-nine word.

Puncture the support of a weight-nine word. The kernel is exactly the span of that word: a distinct supported word and its translate by the punctured word would give two nonzero words inside nine positions, contradicting the minimum. The residual code is a dimension-eight affine evaluation code on 16 distinct sites, with minimum at least five because one of the two lifts adds at most four to the residual weight. Its exact complementary distribution on 5, 6, 7 and 8 is one of (0,112,0,15), (20,56,44,7), or (24,48,40,15). The first has minimum six. Puncturing a weight-six word would leave a length-ten, dimension-seven code of minimum at least three, impossible because its 128 disjoint radius-one balls would contain 1,408 words in a space of 1,024. Thus the first residual distribution is impossible.

For each complementary residual direction with smaller weight q, lift it in the two ways differing by the distinguished weight-nine word. Their smaller weights x,y are obtained from q+j and q+9−j by folding at length 25. This uses each original direction except the distinguished one exactly once. Set coefficients a=(-1,2,-1,2) on residual weights 5–8 and b=(2,-1,-1,2) on original weights 9–12. The finitely many allowed triples satisfy a[q]+b[x]+b[y]≥0. Both remaining residual enumerators have a-score 62. After removing the distinguished nine, four of the eleven original enumerators have b-score below −62, so their lift pairings are impossible. The remaining seven have at least 51 nine-site directions.

At most floor(105/3)=35 directions can have three or more collapsed pairs, since the fifteen flips supply exactly 105 unordered pairs. Therefore at least sixteen nine-site directions have at most two collapsed pairs. It suffices to eliminate this smaller pair budget in the remaining nine-site search.

```bash
python3 exploratory/rank-eight-d160-w15-residual-nine-count.py
```
