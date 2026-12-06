# No consecutive 3-full integers with combined defect support contained in {2,3,5,7}

The cube-free part of a positive integer N is the quotient after removing its largest cube divisor: N=q*a^3 with q cube-free. Its defect support is the set of primes dividing q. The cube part can use arbitrarily large primes even in the following restricted support statement.

There are no two consecutive positive 3-full integers whose combined defect support is contained in {2,3,5,7}. This is an unbounded-in-size exclusion, not a solution to the consecutive 3-full conjecture.

## Exhaustion and the final cubic equations

The [small-kernel catalog theorem](../erdos366-mordell-small-cube-free-kernels/PROOF.md) excludes the covered products qr using the complete published Bennett–Ghadermarzi Mordell catalog and an exact independent extraction. Its separate negative-catalog proof excludes a cube endpoint for this support. Its exact residual coefficient and congruence sieve leaves only the three unordered pairs (q,r) = (6,1225), (36,1225), (98,225), with both possible signs for r*b^3−q*a^3.

Fix one of these pairs. Set X=r*b and Y=a. If the two positive endpoints differ by one, then

    X^3 − q*r^2*Y^3 = ±r^2.

Conversely integral X,Y at a chosen sign can generate the corresponding consecutive pair exactly when X,Y>0, r divides X, and a=Y, b=X/r give both 3-full endpoints. The last condition is rad(q) dividing a and rad(r) dividing b. The transformations are checked directly in the supplied Python checker. The three cubic polynomials are irreducible: q and r are coprime, and a nontrivial prime of cube-free q has valuation one or two in q*r^2.

## Certified exact computation

The [official PARI/GP documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html) specifies that `thue` returns every integer solution and that `thueinit(P,1)` is the unconditional option, not the GRH-dependent default. We used that flag for each polynomial in official [PARI/GP 2.17.4](https://pari.math.u-bordeaux1.fr/download.html), built from release source pinned at SHA256 02651d99c391007d384b3fadbc20abc6916b77036f9e496c99e9ce8688ca4b53. No numerical magnitude bound was imposed.

The exact output returned **zero integer points for each of the six polynomial/sign combinations**. The separate Python verifier checks all six tags, actual end marker, the coordinate equation for any returned point, the exact odd-sign symmetry of solution sets, and the divisibility filters; it returned zero positive 3-full pairs. The substantive guarantee that each list is complete is the certified PARI computation, not the Python check alone.

Replay using PARI/GP 2.17.4 and Python 3:

    set -o pipefail
    gp -fq support4-certified-thue.gp 2>gp-stderr.log | python3 support4-thue-verify.py

The archived raw checked output, version, and ordinary stack-setting warning are provided. No bundled executable or third-party catalog data. The relied-on Mordell completeness and the certified Thue solver are not verified in Lean. [The adjacent arithmetic transfer](../erdos366-cubefull-mordell-transfer-lean/README.md) and the canonical root decomposition have separate Lean proofs. No literature-priority claim.
