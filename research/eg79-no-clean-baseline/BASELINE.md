# Order 79, no clean hexagon: verified nonpure-core baseline

This is a conditional three-port-arm reduction, not an exclusion of Order 79 and not Lean-verified. All surviving profiles below are necessary arithmetic possibilities, not graph witnesses. The former order-77 scanner is moved only after verifying each global or local size constant.

## Graph reduction

Let the arm have 79 vertices, with precisely three degree-two ports on the plus side and all other vertices cubic. If its sides have sizes P,Q, degree balance gives 3P−6=3Q and P+Q=79, so (P,Q)=(40,39). At most six minus vertices neighbor a port. Retain any 33 minus vertices avoiding those neighbors and all 37 nonport plus vertices. Every retained minus line keeps all three edges, so the graph initially has 99 edges and excess e−p−q=29. A retained hexagon would avoid the ports and their neighbors in the original graph, contradicting no clean hexagon. Together with the assumed absence of C4,C8,C16, this gives girth at least ten and no C16. Removing isolated vertices increases excess by one, and removing degree-one vertices preserves excess; the stripped core is nonempty. Thus
`p≤37, q≤33, e≤99, e−p−q≥29, max(2p,2q)≤e≤min(3p,3q)`.
The degree-two minus count s=3q−e satisfies s≤2q−p−29 and p≥(q+29)/2. Hence s≤(3q−87)/2≤6. Replacing each deficient minus line by an edge between its two plus endpoints gives a simple max-degree-three graph of girth at least five. The old forest and short projected-cycle generator remains complete: with at most six edges the only cyclic possibilities are a C5 or C6 with enough isolated vertices, and at six edges a C5 plus a pendant or disjoint edge.

## Why the three fixed constants remain fixed

1. **Off-root demand r=31−p.** At a cubic plus point off all deficient minus lines, the three depth-one lines are cubic; there are six depth-two plus points, d of them deficient. The depth-three lines number 12−d. If g are deficient lines, the depth-four plus count is 24−2d−g, so total radius-four plus count is 31−2d−g. Girth prevents repetitions. Therefore g≥max(0,31−p−2d), and g≤s. This yields the same Hall prefix test as earlier: for any k off-points a given D can reach at most min(k,G_D) in the radius-three count, where G_D bounds the D→plus→ordinary line→off point continuations. In particular the mandatory mixed degree test applies only if r>s. No order-dependent change occurs in this fact.
2. **Zero-line slack 31−q.** A zero minus line has three cubic depth-one points and six distinct depth-two lines. For a depth-one point x, define t(x) as its number of deficient minus lines and d(x) as its number of deficient distance-two plus neighbors. From its two outer lines, the number of next plus vertices is 4−t(x), and d(x) of those are deficient. They therefore yield 8−2t(x)−d(x) depth-four minus lines. Thus the radius-four minus ball contains 1+6+sum_x(8−2t(x)−d(x)) = 31−sum_x(d(x)+2t(x)). Its complement of size sum_x(d(x)+2t(x))−(31−q) is exactly the zero-line slack. The total slack bounds missed unordered zero pairs twice; the previous distance-two/four budget is therefore valid unchanged, even when q>31 and the constant term is negative.
3. **Full-line root bound q+74.** The same off-root tree has 15−d minus lines, hence q−15+d outside lines, and p−31+2d+g exterior plus points. Any outside line meeting an exterior can be charged once to an exterior incidence, so there are at most 3(p−31+2d+g). An outside cubic line with no exterior meets each of the three top branches once: visiting one twice would give C4/C6/C8. Its choices of the depth-two halves have pairwise Hamming distance at most one across full cubic lines, or two opposing branches give C16. Thus two of the half choices are fixed. Two lines using the same ordered pair of depth-three grandchildren in those halves would close C4/C6/C8, so at most four full cubic lines exist. The only remaining outside lines are deficient, at most s−g. Putting these together gives
   `q−15+d≤4+3(p−31+2d+g)+(s−g)`,
   equivalently `q+74≤3p+5d+s+2g≤3p+5d+3s`. The scanner tests d=0,1 (off000/off001), as before. The 74 is independent of the arm's total order.

The inherited type-profile moments, mate charges and midpoint/port-star tests use only the core degrees, girth ten and no C16. As a cross-check, for a line of degree n with k cubic plus neighbors, w(n,k)=n(n−1)+2k(n−1)+k(k−1). Its linear bounds are w(3,k)≥4+6k and ≥8k, w(2,k)≥6k−4 and ≥8k−8. With total cubic plus incidence count 3h, h=e−2p, the W bound is max(4q+18h−8s,24h−8s). The short-walk depth loss at a deficient line is at most 5 times its direct excess-degree sum ≤20 per line. Thus the first moment row test 3(S+W)−20s≤(q−1)e remains applicable. No grid, moment or packing check introduces an order-dependent size not accounted for above.

## Replay and frontier

Run, in this directory:
```
node grid79.js > GRID.log
node nonpure79.js > SCAN.log
python3 check.py > SUMMARY.log
sha256sum -c SOURCE.sha256
```
check.py independently enumerates the Hoory grid by e and derived side intervals with binary lifting for the fixed-point exponent bounds, compares the entire 40-triple first-moment grid, and validates all 27 nonpure output rows. The migration is reproducible against the archived order-77 source: its only source changes are the global p,q,e maxima and minimum excess. There are 54,187 signatures, 182,731 mate charges, and 3,787 signature exclusions. All 24 nonpure cores not listed below have no surviving signature.

| Core (p,q,e) | D count | Signatures | Excluded | Escapes | Escaping ordinary profiles | Old minimum gap |
|---|---:|---:|---:|---:|---:|---:|
| (34,33,96) | 3 | 10,656 | 2,290 | 8,366 | 5 | −78 |
| (35,33,97) | 2 | 26,310 | 244 | 26,066 | 27 | −239 |
| (36,33,98) | 1 | 15,968 | 0 | 15,968 | 42 | −370 |

The listed escapes are not excluded by this baseline. This packet does not address pure-minus or clean-hexagon cores.

Archive SHA-256: `6f288d327a27c0d2a621a01cc2c8d934f6718a225d183115fcb65017f0a9f8c6`. Two separately generated full baseline outputs agreed byte-for-byte. In a cold extraction, the independent arithmetic roster verifier and grid replay reproduced the archive's exact summary.
