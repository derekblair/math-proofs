# Unbounded inward forests with multiple outgoing singleton leaves

**Theorem.** Let r≥1. Let F be an arbitrary oriented forest of nontrivial rooted components with total b vertices, let b≥2, and suppose

    n ≥ 2b+1 + ceil(3(r−1)/2).

Make a tree on n vertices by attaching every component's chosen root toward a new hub p, adjoining n−b−r−1 inward singleton leaves at p, and adjoining r outgoing singleton leaves at p. Every tournament on 2n−3 vertices contains this oriented tree. The arc reversal has the same bound. If b=0, the mixed star is covered under the assumption n≥r+2 and r≥1 (both signs present); the pure-star case n=r+1 is not asserted and fails in a regular tournament of order 2n−3 for n≥3. Forests of nontrivial components cannot have b=1. The theorem concerns an inward forest plus outgoing singleton leaves only, not arbitrary outgoing branches or a complete deficit cutoff.

This strengthens the [one-outgoing-leaf variant](ONE-OUTWARD.md). In particular n≥2b+2r−1 or n≥2b+3r−2 are weaker sufficient conditions for b≥2. There is no finite capacity atlas premise. No claim of historical priority or full Lean verification.

## Working host

Put s=r−1. Given the original host H on 2n−3 vertices, delete Z={v:d⁺_H(v)<r}, obtaining the working tournament T. Since the mean internal outdegree of Z is (|Z|−1)/2 and each of its vertices has global outdegree at most r−1, |Z|≤2r−1. Therefore

    Q=|T| ≥2n−2r−2 ≥ q0+u,  q0=4b−2,  u=2ceil(3s/2)−2s ≥s.

Choose a max-indegree p in T, with indegree m and S=N⁻_T(p). Then m≥ceil((Q−1)/2)≥n−r−1≥2b−1. The hub has ≥r successors in H by its selection outside Z. Reserve any r of them. They all lie outside S; some may be in Z and therefore are automatically unavailable to the subsequent working-tournament embedding.

For b=0 with both signs, the sole required inward singleton count n−r−1 is at most m by the same estimate (Q≥2); select those leaves from S and the reserved r successors. For b=2, the only nontrivial component is one oriented edge with a marked endpoint. Place it in two vertices of S preserving the orientation and mark. Place n−b−r−1 inward singletons in remaining S as m≥n−r−1. In either case use the reserved successors for outgoing leaves.

For b≥3 and at least two components, join their chosen roots along a path of artificial arcs with any orientation, forming an oriented tree B on b vertices. Every chosen root is now internal, because each was nonisolated even before the path was added. If one component, use it as B and preserve its distinguished root even if it is a leaf. It suffices to put all of B's internal vertices and the distinguished root (when present) in S, since then all genuine component attachments point toward the hub. Artificial arcs may be ignored at the end.

## Reused capacity and leaf repair criterion

Let ℓ be the original number of leaves of B. Let A(v)=ceil((18v−23)/7) be the all-orientation cap of [Ai–Lian, Theorem 1](https://arxiv.org/pdf/2608.11667#page=1) for v≥2 (includes bi-arborescences), and F(v,ℓ)=floor(3(v+ℓ)/2)−2 the integral [Dross–Havet Theorem 4](https://arxiv.org/pdf/1812.05167#page=8) cap. The latter's proof bounds an integer forest quantity γ by (v+ℓ)/2−1 and uses v+ℓ−1+γ seats, justifying the floor. If m≥min(A(b),F(b,ℓ)), directly place all of B in S and finish. Otherwise m≤A(b)−1≤(18b−24)/7 and m<F(b,ℓ).

Call a T-vertex low if its working indegree is at most b+s−1, and let K count them. Set x0=m−b+1 and x=x0−s; let q=q0+u and D(v)=vm−binom(v,2). The function D decreases at integer v≥q0 since m<q0. In particular D(q)≥D(Q)≥0, the last inequality because m is maximum indegree; if x>0, total score deficit gives Kx≤D(Q)≤D(q). We will show xW>D(q) for a nonnegative repair threshold W below, which itself implies the required x>0.

Choose 1≤t≤ℓ−1 original leaves to trim, none a designated root in the one-component case. Each sits off a genuine parent retained in the connected b−t-vertex core B0, so leaves cannot increase under the deletions. Let U≤m be a rootless cap for B0, E=m−U. If K≤W=E, discard all lows in S and embed B0. Alternatively W=2(E+1−t) suffices: in a median order of the low vertices of S, discard its first min(E,K') (where K'≤K is the number actually in S); a retained low at zero-based index j≥E has at least ceil(j/2) earlier predecessors by feedback, of which at most j−E are not discarded. Thus E−floor(j/2)≥t of its predecessors are outside the core embedding when K'≤2(E+1−t). This embeds B0 in S, with at least U available seats.

Reattach its t leaves greedily in T, avoiding p and all reserved successors. A low parent of an incoming leaf has t protected predecessors, at most t−1 already used by leaf repairs. A nonlow parent has indegree at least b+s, yet at most (b−t−1)+(t−1)+r=b+s−1 of its predecessors are used by the core, other repairs, and reserves. The hub p is **not** a predecessor of any parent image, since every core vertex is in S and points to p. For outgoing leaves, all T vertices have outdegree at least Q−1−m≥(10b+3)/7+u≥b+s+1; at most b+s members are occupied by other core/repair vertices, reserved successors, and p. Thus repairs work in any order. B's roots stay in S, and S retains at least m−b≥n−b−r−1 seats for the ordinary hub-inleaves.

## Quadratics at arbitrary s

Let T0=floor(19b/40); for b≥3, 1≤T0≤b−2.

**If ℓ≤T0**, take t=ℓ−1, U=F(b−t,ℓ)=floor(3(b+1)/2)−2≤(3b−1)/2, and W=m−U>0. The base low-leaf inequality of the one-outgoing-leaf proof gives

    x0W−D(q0) ≥ 89b²/6400+63b/32+2>0.

For completeness it comes from the polynomial
(x_0^2-(9b/2-3/2)x_0+(2b-1)^2), decreasing for (x_0≤97b/80−2); the latter upper bound follows from m<F(b,ℓ), and the displayed positive expression is the value at that endpoint. Conversely U≥3b/2−1, so W≤(15/14)b−17/7, whereas q0−m−1/2≥(10/7)b+13/14.

**If ℓ≥T0+1**, take t=T0 and U=A(b−t). The bound U+t−1≤73b/40−13/7<2b−1 implies U≤m and W=2(m−U−t+1)>0. The base expression satisfies

    x0W−D(q0) ≥ 2x0²−Cx0+(2b−1)² ≥ G
    C=(113/20)b−26/7,
    G=(8(2b−1)²−C²)/8.

The reverse ceiling inequality U≥(18(b−t)−23)/7 and t≤19b/40 imply U+t−1≥73b/40−30/7. Thus W≤(209/140)b+12/7, so W−(q0−m−1/2)≤L=9b/140+11/14.

In both regimes the exact change in deficit is

    xW−D(q) = x0W−D(q0) + u(q0−m−1/2)+u²/2−sW.

As u≥s and q0−m−1/2>0, in the low-leaf case the extra expression is nonnegative. In the high-leaf case it is at least s²/2−sL≥−L²/2. Exact expansion yields

    G−L²/2 = 239b²/31360 + 293b/245 − 405/392 >0  for b≥3.

For the last sign, the positive linear term alone exceeds 405/392 already at b=3. Therefore xW>D(q)≥0 in both cases, so x>0 and Kx≤D(q) implies K≤W. This selects the appropriate repair criterion and proves the theorem.

## Cold audit

The separate standard Python script independently instantiates both sufficient integer thresholds for b≤180 over all relevant s and m at the lower cutoff (for s≥2b the direct cap already applies), and rechecks the symbolic completed-square loss. It reports 75,629 low and 606,076 high tested instances with minimum integral margins 34 and 21. Run `python3 -B multi-audit.py | diff - MULTI-REPLAY.log`. Exit marker `SUMNER-MIXED-HUB-OUTWARD-SLOPE-THREE-HALVES-AUDIT-PASS`. The stress test is not a premise of the proof.
