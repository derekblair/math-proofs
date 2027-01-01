# All-four exceptional triangle: restrict the zero-pure shell to four extra edges

Use the all-four reduction in the companion packet, with V=H∪P (nine pair-shared, six private vertices), Z of size ten, every Z vertex touching V, and u=k+y≤7 added visible edges. Here k counts non-chart H–P edges and y counts non-chart P–P edges. There are no added H–H edges. The count E(Z)=19+u and the forest property for a visible vertex's neighbors in Z were proved there.

Write h,p for visible H and P vertices with no Z-neighbor. Each invisible H must use both unaccounted slots on added H–P edges, and each invisible P must use its four unaccounted slots on added edges. Hence 2h≤k, 4p≤k+2y. Added edges with both endpoints invisible are counted twice; there can be at most hp+choose(p,2) of them, since no added edges are H–H. Therefore 2h+4p−hp−choose(p,2)≤u. For u=0..7 these necessary constraints give respective upper bounds 0,0,1,1,2,2,3,5 on h+p.

Let m count visible vertices touching Z, and T be the number of Z triangles. There are 42−2u cross edges. At most 42−2u−m Z-edge witnesses are in V, by the forest bound. But this count is exactly 3E(Z)−3T. Thus 3T≥30+5u−max(h+p). In the Wagner link of z, any d-neighbor induced subset has at most f(d) edges, with f(0..6)=(0,0,1,2,4,5,7) and deg_Z(z)≤6. Therefore Σf(deg_Z(z)) bounds 3T above. Independently, degree lists must be graphical (Erdős–Gallai). For the j highest-degree vertices, their induced edges are at least E(Z) minus the sum of the remaining degrees, and at most floor(j²/3) by K4-freeness and Turán. The exact small integer enumeration in counts.js finds no lists for u=6,7 and exactly these two lists for u=5:
```
0,4,4,4,6,6,6,6,6,6
0,4,4,5,5,6,6,6,6,6
```
In the second list the two triangle bounds are both 53, impossible modulo three. In the first they are 53 and 54, so 3T=54 and every vertex attains its local f(d) bound. Its positive-degree graph is on nine vertices, with degrees (4,4,4,6,6,6,6,6,6); the complement thus has degrees (4,4,4,2,2,2,2,2,2), with these degree classes fixed on the labels. The terminal enumerates complements exactly by their consecutive adjacency rows. It finds 30,720 labeled complements, 90 K4-free corresponding Z graphs, and none where all degree-four links have four edges and all degree-six links seven. Thus u≤4.

Replay: `node counts.js | diff -u COUNTS.log -`; `node u5-terminal.js | diff -u TERMINAL.log -`. This does not exclude u=0..4 or claim a Lean result.
