# Exact recovery at the first nonminimal shared cusp

This is a rigorous local improvement to the existing deterministic listing dispatcher, in the opposite original-axis case p=3<q with q equal to 4 or 5. By reflection the other polarity is identical. It does not certify a new all-profile exponent by itself.

Let G be a retained irreducible high auxiliary of bidegree (A,B), A≥p and B≥q, and let F0 be the gap-zero binomial with signed value sigma in {−1,1} at a target. Its toric intersection degree is qA+pB. At the first nonminimal degree d=2pq+p the bidegree must be (p,q+1); larger degrees admit the usual bound with denominator at least d+1.

If contact at the common cusp is at most d−1, each projected axis has at least one unit of short-range contact mass in the existing weighted lift. For long and short ranges Lp,Sp,Lq,Sq the exponent is at most
    f+h+(p Lp+q Lq)/d−[p(Lp−Sp)+q(Lq−Sq)]/d².
The two projections use the same witness of contact deficiency; statistical independence is not needed.

At full contact d, restrict the homogeneous slots to toric weights qi+pj for 0≤i≤p and 0≤j≤q+1. Exactly two pairs of slots collide, the binomial pairs shifted by zero or one slot along the q-axis. This follows because gcd(p,q)=1, so all collisions have difference vectors ±(p,−q). The sole top slot is b_p^p a_q^(q+1) in the chosen orientation. Vanishing of the lower slots gives
    G=F0 (alpha a_q + gamma b_q)+beta b_p^p a_q^(q+1).
Recover this representation by exact coefficient comparison and clear denominators. The coefficient beta is nonzero on the irreducible high branch.

At the signed gap target, beta b_p^p a_q^(q+1)=−sigma(alpha a_q+gamma b_q). If gamma is nonzero then a_q divides gamma: a_q and b_q are from opposite consecutive endpoints, so coprime. If a_q fits the established smooth sieve, use the earlier batched product/remainder-tree algorithm on the eligible gamma coefficients and enumerate power-scale divisor candidates. The number of divisors is subpolynomial for the bounded bit size. Scan the small original b_p interval. The linear equation determines b_q, and the signed gap gives a_p by an exact p-th root. Reject nonintegral, nonpositive, out-of-box and noncandidate records. The cost exponent is at most f+h+y_p, plus arbitrary fixed epsilon from the inherited bit bound. This uses only bounded smooth factorization.

If gamma is zero, scanning b_p instead determines a_q by the exact positive q-th root of −sigma alpha/(beta b_p^p). Then use the existing q-root CRT progression for b_q; both the recovered a_q and held-out a_r must fit the sieve. With r=12−p−q its extra scan term is max(0,y_q−q x_q−r x_r), so the total is at most f+h+y_p plus that term. The zero right side gives no positive target.

The exact local recovery control confirms the opposite-axis event gaps and both sieve gates remain strict at the explicit obstruction. It also checks the additional CRT scan term vanishes strictly, and that the resulting larger-degree, short-contact, and full-contact bounds are strictly below 0.2221. Hence this removes the specific obstruction and a relative-open neighborhood of the normalized face. A complete independent cover still must handle the remaining neighborhoods, orientations, and boundary cases.

Run `python3 recovery.py | cmp - RECOVERY.log`; this uses obstruction.py in the same directory.
