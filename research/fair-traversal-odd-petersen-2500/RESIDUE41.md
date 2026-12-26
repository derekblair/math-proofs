# Fair Traversal for b=24, a=41 mod 48

**Theorem.** For all \(a=41+48z\), \(z\ge0\), the graph \(GP(a^2+576,-a/24)\) has fair traversal. This and [the companion residue-43 proof](RESIDUE43.md) cover both missing \(b=24\) classes identified by [Kao v1.18.0, §9.4](https://raw.githubusercontent.com/koolkao/gillibert-fair-traversal-abelian/main/NOTE.md). This does not imply an all-order proof for the other \(b=24\) classes whose recorded results were computational, or full Fair Traversal. There is no Lean check yet.

Here \(b=24\), \(c=17\), \(m=a^2+576\), \(k=(cm-a)/b\), \(P(i,j)=i+jk\bmod m\). Omit the row \(-a,\ldots,-1\) and the spokes in the vertical dominoes starting at
\[
(-3,7),(-2,1),(-2,11),(3,2),(4,6),(5,12).
\]
Take outer endpoints \(P(3,14),P(4,19)\). Apply the nine switches in residue41_compact.py in the indicated order. The greedy switch search stalled at three components for lengths up to 14; the penultimate switch has length 16.

## Local proof and phase changes

Use the same gap argument and notation \(R_r=((cr\bmod b)m-ra)/b\) as in [RESIDUE43.md](RESIDUE43.md). The outer events are ordered by \(cj\bmod b\), breaking ties by \(i\): all event rows lie strictly between 0 and \(b\), and \(m>44a+6b\) holds from \(a=41\) onward. Their parities are fixed because \(m\) stays odd and under \(a\mapsto a+48\), \(k\) increases by \(68a+1630\), an even number. At the first base, the sorted off-row positions (degree 0 marked *) are
~~~
281, 454, 559, 936, 941, 1007*, 1107, 1114,
1489, 1596, 1767, 2049*, 2149, 2156.
~~~
Include the degree-2 position 0 and block \(m-a+1,\ldots,m-1\); the odd/even gap criterion holds around the whole outer rim. For the inner rim, the negative-coordinate dominoes add offsets \(7,8\) after \(R_2\) and offsets \(1,2,11,12\) after \(R_1\). The positive-coordinate ones add offsets \(a+j,a+j+1\) after \(R_{b-1-i}\) for each of \((i,j)=(3,2),(4,6),(5,12)\). These insertions split their original odd gaps \(a+b\) into odd gaps. Every other group gap is \(a+b\), and the within-group gaps and wraparound gap are \(a\), as proved in the residue-43 argument.

The switches use only columns \(-2,-1,0,1,2,3,4\) and rows \(2,\ldots,21\) in the unnormalized coordinates. Hence none enters the wide contraction bands. For a nonnegative switch column the canonical cell lies in the extension and the inner query is at offset \(a+j\) after \(R_{b-1-i}\); for a negative switch column its inner query is at offset \(j\) after \(R_{-i-1}\). Outer queries in both cases are at offset \(i+1\) after \(R_j\). The last predecessor defect and the offset parity are fixed by the above tables and formulas. All switch alternations and their intersections therefore have the same local bit pattern as in the first base, also after the earlier switches. The final spoke count is \(m-a-40\): twelve spokes are omitted by the dominoes and twenty-eight more in total by the switches. Its triple is at least \(2m-1\) for every \(a\ge41\).

The central horizontal phases in residue41_compact.py are obtained from the sorted outer events exactly as for residue 43, now with \(k\) odd. Each even/odd pair is complementary. The separate cap test also passes: \(C_1=C_{16}=0\) and \(a-1=b(1+2z)+16\), giving oppositely phased top and bottom cap rows in aligned coordinates. The central ladder width, cap interval, left shift, thin strip width, and seam maps are otherwise identical to the residue-43 proof. In the lower and extension boundary bands all extra-event offsets relative to their grid columns and group origins remain fixed, including the extra events at offsets 1 and 2 previously absent in the other class. Neither these events nor any switch reaches an inserted regular row with \(48\le j<96\), or its boundary terminals. The [general strip lemma](GENERAL-STRIP.md) proves that insertion of those rows replaces the old seams by paths; strip41_signature.py independently checks all twelve replacements on 2,616 vertices.

The exact bases \(a=41,89,137\) and the same length-48 step for \(a\ge137\) now prove all orders. The literal replay checks component counts \(10,9,\ldots,1\) for the nine switches and the independent path checker verifies each spanning path. The reduced replay matches the literal path after deleting contracted vertices. The [averaging argument](PROOF.md) gives the fair multiset.

~~~sh
python residue41_compact.py 329 --compare 329
python strip41_signature.py
~~~
