# Exact even-dimensional and additional prescribed-star maxima

This is the same parity prescription as the exact Q9 result: one center axis, N leaf axes, even parity on every center–leaf coordinate square and odd parity on every leaf–leaf square, with no all-positive square. Write S_{N+1} for its largest positive-edge count. This is not the unrestricted square-free extremal function. It is also not B_{N+1}, which requires both colour classes square-free but does not prescribe parities.

## Hole-removal formula

Choose the lower Q_N leaf facet. Its signed adjacency is fully frustrated, hence differs by a switch of vertices from the canonical adjacency A. Write s(x)∈{±1} for that switch, and let W be the set of positive center edges, U its complement. Put f(x)=s(x) on U and f(x)=0 on W. For a lower edge xy with canonical sign a(x,y), its signed value in the lower layer is a(x,y)s(x)s(y). The mixed square forces the same upper sign when x,y have matching center signs; it forces the opposite upper sign when they do not. For x,y∈W the two matching signs must both be negative (otherwise that square is all positive). For x,y∈U any shared sign is allowed. Thus

    P = N·2^(N−1) + E_U − e(W) + |W|,

where E_U is the sum of the switched signs over retained leaf edges internal to U and e(W) counts unsigned leaf edges internal to W. A prescribed W and switched signs are legitimate exactly when every leaf edge internal to W is switched negative; all leaf-only squares have odd parity regardless of switch.

If fill a hole x, keeping the switches elsewhere and choosing the better of the two signs at x, the resultant configuration is valid: all remaining-hole internal edges keep their signs and newly retained x has negative center edge, so no new all-positive mixed face. If q(x) is the number of adjacent holes, the score change is

    q(x) − 1 + |(Af)(x)|.

Take a maximizing signing with fewest holes. Any hole with q≥1 is removable without lowering the score, so W is independent. When N is odd, each independent hole has N occupied neighbors, and (Af)(x) is a sum of an odd number of ±1 terms. It cannot vanish: that hole is also removable. Hence W is empty for **every** such maximizer when N is odd.

With W empty, both leaf layers are identical and all center edges negative. Any optimal fully frustrated Q_N signs may be doubled. Consequently, for every even total dimension N+1≥2,

    S_{N+1} = 2·(N·2^(N−1)−F_N).

This gives explicit exact full-star examples at total dimensions 64 and 68 by using the constructions in FAMILY.md (double those optimal leaf signings, add only negative center edges).

## Large exact two-field leaf dimensions

Suppose N has an odd/even parity opposite to an integer r≥5, and the fully frustrated optimum attains the moment upper mean μ=(N+r²−1)/(2r), equivalently some signing has all local fields r±1. Such N include N=r²+1 by Wang Theorem 1.1, and the additional odd dimensions in FAMILY.md. The odd N proof above already covers half of these. To cover even N also, use the same maximizing independent W, write k=|W| and t(x)=f(x)(Af)(x) on U, and note:

1. Σ_{U} t=2E_U; Σ_{U} t²≤N(2^N−k) because A²=NI and f² is the U indicator.
2. The parity of t(x) is N−q(x). Since r has parity opposite to N, (t(x)−r)²≥1 for even q and ≥0 otherwise. There are at most Nk odd-q sites (sum of q over U equals Nk for independent W).

Thus

    4rE_U ≤ (N+r²−1)(2^N−k) + Nk
    E_U+k ≤ ((N+r²−1)/(4r))·2^N + [1−(r²−1)/(4r)]k.

The coefficient of k is strictly negative for r≥5. The fully frustrated leaf construction doubled with no holes attains the first term plus the baseline N·2^(N−1); therefore no maximizing independent W can be nonempty. In particular for every integer r≥5, the full-star exact value at total dimension r²+2 (N=r²+1) is (r²+r+1)·2^(r²).

## Power-four leaves

For any N≥4, spectral radius sqrt(N) follows from A²=NI. On independent-hole configurations the signed retained-edge sum is at most sqrt(N)(2^N−k)/2. Combined with the formula, the loss per hole is sqrt(N)/2−1≥0. For a power of four N, the constant-field fully frustrated leaf construction attains the spectral leaf bound, so the full-star exact value at total dimension N+1 is (N+sqrt(N))·2^(N−1). This is an additional odd-total-dimensional family. None of these statements imposes a leaf translation period.

References: [Wang v1](https://arxiv.org/html/2611.14906v1), especially Theorem 1.1, Proposition 5.4 and Section 6. The hole-removal argument is independent of catalogue completeness or computational Q9 reductions.
