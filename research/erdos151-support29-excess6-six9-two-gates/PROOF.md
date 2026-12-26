# Two exact gates for the six degree-nine exceptions

Use the same support-29 ambient/core assumptions of the [pinned support-29 local sieve](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md), with surplus six and F-degrees (9^6,8^23). In this exact surviving roster each of the following independently gives a contradiction:

1. There is no exceptional high edge, i.e. no codegree-four edge between degree-nine vertices.
2. All six degree-nine vertices each have exactly two high incidences.

These do not exclude the full roster. The first gate below is structural after the surplus-six local chart sieve. The second uses one explicit signed seed and finite exact typed completion, not Lean.

The surplus-six atlas uses Δ=6−2(f−8). It has four degree-nine charts, with independent high slots and (high,low) profiles (2,1), (2,1), (2,3), (3,0). An h2 degree-nine vertex sends bridge lows to its common low slots at its two high neighbors: exactly one if l1 and two if l3. Each ordinary high-bearing vertex (F-degree eight) sends two bridge lows, with both high neighbors as the exact witnesses. Ordinary no-high vertices have 0,2,4 low slots. No bridge can be sent twice: its two witnesses would each have adjacent high slots, impossible in any degree-eight or degree-nine chart here. Moreover a sent low cannot enter a high-bearing ordinary vertex. Otherwise, apart from the already excluded double-send, the ordinary nonbridge low slot meets at least one of its receiver's high slots (verify in the literal h2 charts). Such a high neighbor is one of the sender's two exact witnesses. It then has adjacent high slots at the sender and receiver, also impossible.

Let x count exceptional high edges, r count degree-nine vertices with exactly two highs, and u=P+Q+R count ordinary high-bearing vertices classified by number of exceptional high neighbors. Counting at the exceptions and whole high graph gives H=2P+3Q/2+R+x, and all sent lows distinct give L≥2u+r; Seymour gives L≤H. Thus Q/2+R+r≤x. Also H=u+(18−r)/2 (the exceptional high count totals 18−r) and hence 0≤u≤9−3r/2. In particular r is even.

## 1. No exceptional high edge

If x=0, then r=Q=R=0. Each exception has h3/l0, all three high neighbors ordinary P vertices. The sum of the exceptional high incidences gives P=9. Thus H=L=18, all lows are sent by P vertices, and every low receiver is ordinary no-high (no exception has lows, and high-bearing ordinary receivers are forbidden). Every low receiver has either two or four inputs. Its low slots cannot be adjacent, because the witnesses of every bridge are exceptional, whereas these are all ordinary P senders.

At a receiver of two P bridges, the unique no-high two-low chart has disjoint witness pairs. The four witness slots induce the matching of two cross edges: every one of the four witness slots meets exactly one other witness slot. At a receiver of four P bridges, use the no-high four-low chart with independent low slots. The displayed row [48,144,96,192,67,133,28,42] has four witness slots, each adjacent to exactly two low slots; these four witness slots again induce a matching of two edges. The other no-high four-low chart has two low-slot edges, impossible here. Every witness is exceptional by the definition of P. Because x=0 and l=0 at all exceptions, all the edges of those matchings between witnesses are mid.

Fix one exception e. Three P sources use e as a witness, each with two bridge targets, so there are six source-sink incidences counted at e. At most two can go to one sink at e, by both literal receiver charts. Each distinct sink z counted at e forces a distinct mid–mid link edge of e, from z to the exceptional witness matched to e in z's link. Both slots at e are mid (no highs internal to the exceptions, z ordinary no-high, and h3/l0 at e). The unique h3/l0 degree-nine chart [112,224,448,448,385,259,15,30,60] has only three mid–mid edges. Hence e has exactly three sinks carrying two incidences each. A two-input sink would count only one incidence at each of its four distinct witnesses, impossible; thus all sinks have four low inputs. But 18 is not divisible by four. This proves the first gate without any search over cores.

## 2. Every exception has two highs

Now r=6, hence u=0. Every exception has exactly one sent low from the inequalities H=6, L≥6, so every local exceptional signature is h2/l1, and all six lows are sent from the exceptions. The high graph on the exceptions is 2-regular and triangle-free, hence a six-cycle. No exception can receive another sent bridge (this would be a duplicate or exceed its only low slot). Each low receiver is ordinary no-high.

There cannot be a four-input receiver: if four vertices of the six-cycle send to it, the induced F-edges between the four low source slots include the induced high edges of the six-cycle. This induced subgraph is never independent. Of the permitted low-low graphs in the no-high four-low charts, the only remaining one is two disjoint edges. In C6 this forces the two omitted vertices antipodal, since omitting adjacent vertices leaves a path on four, and omitting vertices at distance two leaves a path on three and an isolate. In the two-matching-edges row [40,80,224,193,130,5,14,28], the four low slots each have a distinct mid partner. But their remaining witnesses, besides their adjacent low mate, can come from only the two omitted exceptional vertices. This is a contradiction.

Thus exactly three receivers receive two bridges each. The two sender slots are nonadjacent and have disjoint witness pairs in the unique no-high two-low chart. Their two source vertices on C6 are necessarily antipodal: distance one gives adjacent inputs, distance two gives shared high witness, and the only remaining distance is three. Each receiver is adjacent to all six exceptional vertices, with exactly the antipodal pair low and the other four mid. The entire graph induced by the exceptional vertices is exactly the initial six-cycle: in the receiver's link both low vertices see only their own two prescribed high witnesses, and the four mid witness slots induce exactly the cross matching already present on C6. The three receivers are pairwise nonadjacent; if one saw another, this would give a third witness to its low edge to a sender, since both receivers see all six exceptions.

This is a single necessary signed seed: E induces the labelled high C6, each of three independent sinks sees all E, with codegree 2 for its antipodal pair, 3 otherwise. The runner regenerates the A=6 charts and executes the exact typed completion of this seed, with no further geometric assumptions. Both modes reject after 311 node visits, max width 22, no cap or smaller terminal. Both modes also reconstruct the induced-19 positive Fano control at width 21. Replay, Node v24.22.3:
```sh
set -euo pipefail
sha256sum -c SOURCE.sha256
node control.js | diff -u REPLAY.log -
```
