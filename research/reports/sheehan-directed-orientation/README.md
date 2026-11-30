# Fixing the orientation of the starting Hamilton cycle can hide every alternative

**Result.** There are infinitely many simple 4-regular Hamiltonian graphs with a specified oriented Hamilton cycle h such that no Eulerian orientation extending h admits a different directed Hamilton cycle. Each construction nonetheless has a second undirected Hamilton cycle. This obstructs a directed proof strategy, not Sheehan's conjecture.

## Base and incidence graph

Use h=(0,1,2,3,4,5,6,7) and the complementary cycles F=(0,2,5) and (1,3,6,4,7). Each Eulerian orientation extending h must orient each F-cycle coherently, because at each vertex the two unused edges must contribute one incoming and one outgoing arc. Let f be the successor permutation from the oriented F, for one of the four sign choices.

The bipartite arc incidence graph has one left and one right copy of each vertex. Its two edges out of each left copy lead to its h and f successors on the right; each right copy also has degree two. Directed spanning 2-factors are exactly its perfect matchings. Its even cycles are in bijection with cycles of f⁻¹∘h, by alternately following h forward and f backward across the incidence graph. The base graph has a single such cycle for **all four** orientation choices. This finite fact, independently proposed by interactive Gemini 4 Neon XHigh on public math input, is checked by exact permutation enumeration and in `DirectedObstruction.lean`. Hence h and f are the only two directed spanning factors; f has two components. The undirected cycle (0,2,1,3,4,5,6,7) is a different Hamilton edge set.

## Cyclic lifts

For each positive m coprime to 6, replace each vertex v with (v,t) for t in the additive group Z/mZ. A base arc u→v of signed voltage z lifts to (u,t)→(v,t+z), and reversing the arc negates the voltage. Set voltage +1 on base arcs 4→5, 2→5 and 3→6, and 0 on all other base arcs apart from the prescribed reverse voltages. The first nonzero arc is in h, one other in each F-cycle. The lift is simple and 4-regular, since the base graph is simple and each base edge is lifted to a bijection between distinct fibers.

The lifted h and the second displayed undirected Hamilton cycle each traverse base voltage +1: the second retains 4→5 and uses neither 2→5 nor 3→6. Both therefore lift to single spanning cycles of length 8m. Each of the two complementary F-cycles also lifts to a single cycle, of length 3m and 5m. Thus all Eulerian orientations of the lifted graph extending the lifted h still correspond to the same four choices.

During a full base orbit of f⁻¹∘h, each directed h edge and each backwards oriented f edge is used exactly once, because h is a permutation and the base orbit visits every vertex. With the two F signs a,b in {−1,+1}, the net voltage is 1−a−b, one of −1,1,3. All are units modulo m. It follows that each lifted orbit also visits every vertex once. The lifted incidence graph is therefore itself a single even cycle for every choice. As before, its only two perfect matchings are h and f, and f is not Hamiltonian. This proves the infinite obstruction.

`node orientation-cover.js` checks the literal lifted permutations for 50 moduli through 149. `lean DirectedObstruction.lean` verifies the four base permutation orbits and the alternative base orbit with Lean 4.34.1. The graph interpretation and general voltage argument are given above in prose. No priority or general conjecture claim.
