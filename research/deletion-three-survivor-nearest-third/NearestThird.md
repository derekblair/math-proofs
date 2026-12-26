# The exact nearest-third center for every finite three-survivor channel

For each integer n≥36, the minimum L_n in the exact binary fixed-three-survivor capacity formula of [AllNProof.md](../deletion-three-survivor-all-lengths/AllNProof.md) is uniquely attained in its center-length variable by j*=floor((n+1)/3); the outside lengths may be chosen as the two nearest integers to (n−j*)/2. Thus for every n≥6 one may take the three run lengths (m,m,m), (m,m,m+1), (m,m+1,m+1) for n=3m,3m+1,3m+2 respectively. For n=4 and 5 use (1,2,1) and (1,3,1); n=3 is identity. No global uniqueness of the optimal input prior is claimed. This removes the one-dimensional minimization from the earlier exact formula. It does not address the iid deletion channel, and it is an analytic argument with a stand-alone integer interval replay, not a Lean proof.

## Reduction and analytic profiles

Use the earlier full finite theorem for the following three already proved facts: (i) the balanced one-switch ratio R_n is optimal, (ii) L_n may be minimized with balanced outer tails, and (iii) any minimizing balanced-tail center q=j/n lies in (1/10,2/3) for n≥36 (see the [attainment section](../deletion-three-survivor-all-lengths/AllNProof.md#4-analytic-attainment-from-a-minimizing-two-switch-word)). The n≤35 optimal witnesses are from the earlier finite row-hull replay; only n≥36 is new here.

Put t=1/n, q=j/n, l=1−q, a=l/2+z, b=l/2−z, D=(1−t)(1−2t), and p=(n−j) mod 2. Choose z=pt/2; reversal permits either sign. In order 000,001,010,011,100,110,111, the probabilities of these seven outcomes are the following numerators divided by D:
```
[l(l−t)(l−2t), 3qa(a−t), 6aqb, 3aq(q−t),
 3qb(b−t), 3bq(q−t), q(q−t)(q−2t)].
```
The eighth outcome (101) has zero probability. This is direct triple counting by blocks. Let H denote the natural-log entropy of this row, let S=3ql/(1−t), and let M be its 010 probability. For σ in {0,1}, R_σ(t)=H_count/S_bal from the four count probabilities at q_bal=(1−σt)/2, where the count-class numerators are l(l−t)(l−2t), 3ql(l−t), 3lq(q−t), q(q−t)(q−2t); S_bal=3q_bal(1−q_bal)/(1−t). Then
```
F_{σ,p}(t,q) = [H(t,q,pt/2) − R_σ(t) S(t,q)] / M(t,q,pt/2)
```
equals the relevant quotient for σ=n mod 2 and p=(n−j) mod 2. All listed probabilities and denominator factors are positive on the closed rectangle 0≤t≤1/36 and 1/10≤q≤2/3. For example q−2t>0, l−2t>0 and b−t≥1/6−3t/2>0. Thus the generalized real functions are smooth on a neighborhood of their actual domains.

## Convexity and the six comparisons

The exact replay verifies ∂²F_{σ,p}/∂q²>0 on that whole rectangle for all four choices of σ,p. Fix r=n mod 3. Write J=1 if r=2 and J=0 otherwise. The candidate offset k from j* has q=1/3+(J+k−r/3)t and p=(r−J−k) mod 2. Let F_k(t) stand for this profile at fixed σ,r. All profiles |k|≤3 are within the certified q-range for 0≤t≤1/36. The replay also verifies that all six differences
```
F_{−2}−F_0, F_2−F_0, F_{−1}−F_0, F_1−F_0,
F_{−3}−F_{−1}, F_3−F_1
```
have strictly positive second t-derivative on [0,1/36] for all six σ,r choices.

Every difference and its first derivative vanish at t=0. To see the derivative assertion without interval cancellation, regard z as a free variable. The derivative of the underlying quotient in z vanishes by reversal. At t=0,q=1/3,z=0 the row probabilities in the order above are (8/27,1/9,2/9,1/9,1/9,1/9,1/27); their q-derivatives at z=0 are (−4/3,0,0,1/2,0,1/2,1/3). Consequently H_q=4 ln 2−ln 3=R_σ(0), S_q=1, and M_q=0. The q-derivative of the quotient is zero; the remaining t-derivative is common to the profiles. Double integration now proves that all six differences above are strictly positive for positive t.

On the parity of j*, the first two comparisons and strict convexity of F_{σ,p} imply all farther locations on each side have strictly greater quotient. On the opposite parity, the next two comparisons eliminate its two nearest choices; the last two and strict convexity show each of its two outward sequences strictly increases. This uses the monotonicity of secant slopes of a convex function, separately at each fixed t and p. Thus no center in the relevant rectangle except j* can minimize, and the earlier duty restriction excludes the rest.

## Certificate replay

Run `node nearest-third-replay.js` (stand-alone Node 18+). The proof obligations are four compact rectangles and 36 compact segments. A second jet is the interval enclosure of value, first derivative and second derivative, **not** the unscaled Taylor coefficient. Product, reciprocal and logarithm jets use their ordinary derivative rules with each operation rounded outward. Independently enumerated literal triples at lengths 36 through 45 and all seven center offsets test 490 row coordinates against the interval formula; this also detects reversing only one tail on a parity branch.

The interval scale is 2^48 with signed integer floor/ceiling. Each logarithm argument x is normalized as x=2^k v with 1≤v≤2. The 16 positive terms of 2 atanh((v−1)/(v+1)) are truncated downward using integer floors. In units of the scale, the argument error is ≤1, its squared error ≤2 (conservative ≤3), and each repeated power has error ≤3: the recurrence contracts by ≤1/9, multiplies the squared error by at most 1/3, then incurs one unit of flooring. Flooring each term adds at most one unit. Thus the sum error is ≤128 units after multiplying by 2, and the omitted geometric tail is bounded by 2(1/3)^33/[33(1−1/9)], less than one scale unit. The implementation takes the conservative enclosures [lower,lower+200] and uses the signed k when adding k ln 2. Closed children share the exact scaled-integer midpoint, and sign acceptance requires a positive lower endpoint. The hard caps cause a failed replay, never a silent acceptance.
