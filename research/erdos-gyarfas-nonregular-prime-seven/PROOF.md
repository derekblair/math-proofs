# Local commutator orders divisible by 7

The [prime-divisor transfer](../erdos-gyarfas-nonregular-prime-divisor/PROOF.md) extends to 7 for all 13 templates: if a selected noncommuting pair on a template has a commutator of finite order m divisible by 7, then any connected cover with faithful class-two monodromy contains a simple power-of-two cycle. The cycle has length at most 64 if m is odd. For arbitrary m the argument gives the bound max(64, 32·2^v₂(m)). The same generic literal words suffice.

## A collision that already gives a dyadic cycle

Let γ be the normalized gain of a simple dyadic base cycle in the rank-two template, with primitive horizontal displacement ℓ. Suppose a same-base collision difference δ has horizontal displacement kℓ where |k| is a power of two. In the universal rank-two class-two group δ differs from γ^k by a power of the central commutator c. Thus if δ hits any sheet, γ^k c^s fixes some sheet, for an integer s.

Choose a normalized word t with horizontal displacement of determinant ±1 against ℓ (possible by primitivity). Conjugating by t^j changes the exponent s by ±kj without changing γ^k. Since k is a unit modulo the odd part of m, choose j making the new exponent a multiple of that odd part. The conjugate still fixes some sheet, and its central factor now has 2-power order. Taking the 2^v₂(m)-th power shows that γ^(k·2^v₂(m)) fixes a sheet. The corresponding orbit under γ has power-of-two length. Lift the simple base cycle along that orbit: distinct positions within the base cycle are distinct base vertices, and different traversals over a fixed base vertex have distinct sheets by transport. This gives a simple dyadic cycle. The actual short base cycles used have lengths 4 or 8, and |k|≤4 by the displacement bounds, giving the stated estimate.

Consequently a difference of this kind can be omitted from the main collision roster. If any omitted difference hits at any sheet, the conclusion is already proved by the previous paragraph. If none hits, such differences cannot spoil the 64-step literal cycle.

## Exact remaining roster

The independent replay enumerates the simple dyadic base cycles directly to obtain the primitive directions eligible for the shortcut. It reads the 13 existing integral-closure words, checks each projected edge and every same-base pair, removes only differences certified by those dyadic circuits, and counts the remaining primitive-direction and log-central-ratio keys in each slope modulo 7. The largest remaining bucket is 5. All nonzero coordinate differences are bounded by 5, so a nonzero horizontal displacement cannot vanish modulo 7. Zero horizontal differences are nonzero central powers with absolute tensor coordinate at most 5, hence cannot collide. The stabilizer-line and common-power argument of the prime-divisor transfer now excludes at most five residues of j modulo 7. This proves the claim whether or not any shortcut fires.

Replay from this directory:

    node replay.js ../erdos-gyarfas-all-class-two-ladder-covers/rank-two-witnesses.json ../erdos-gyarfas-six-cubic-class-two-covers/shape-witnesses.json

Together with the previous result this gives the local transfer for a commutator with any prime factor at least 7. It does not settle commutator orders supported on 2, 3 and 5. This is a proof on paper with exact finite replay, not a Lean verification.
