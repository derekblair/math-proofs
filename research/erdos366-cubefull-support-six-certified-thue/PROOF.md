# No consecutive 3-full integers with combined cube-defect support in the first six primes

The cube-free part of a positive integer N is the quotient after removing its largest cube divisor. If both endpoints' cube-free parts use only primes in {2,3,5,7,11,13}, they cannot be consecutive 3-full integers, irrespective of the endpoints' size. This is an unbounded-in-size restricted exclusion, not the full conjecture.

Write U=q*a^3 and V=r*b^3 with coprime cube-free q,r. For 3-full endpoints rad(q)|a and rad(r)|b. Each of the six allowed primes has five placement choices, so there are 15,625 directed coefficient assignments and 7,813 unordered ones; (1,1) is the only fixed swap. The [certified support-five result](../erdos366-cubefull-support-five-certified-thue/PROOF.md) covers 1,563 without 13, and the [proved small-kernel result using the complete primary Mordell catalog](../erdos366-mordell-small-cube-free-kernels/PROOF.md) covers 406 others. No new cube-endpoint case is shortcut by the separate 7-only-defect theorem: every remaining such new case includes 13. Exact necessary congruences in 61 moduli exclude 5,258 more. They use A=q*rad(q)^3 and B=r*rad(r)^3 and require A*cube residues to meet 1+B*cube residues. Negating both variables shows this is necessary for either sign. The recursive/bitset and Cartesian/set implementations agree on each exact roster entry and its first failing modulus.

There are 586 unordered cases left. Choose an orientation to minimize the tuple (D0,q,r,d) where q*r²=d³D0 with cube-free D0. Since q,r are coprime and cube-free, d is the product of primes squared in r. Thus r/d=rad(r) and J=r²/d³ is integral. With X=(r/d)*b and Y=a the exact signed equation is X³−D0*Y³=±J: rJ=(r/d)^3 and D0=qJ. Conversely positive X,Y with r/d dividing X give the indicated consecutive endpoints, which are 3-full only if the two rad-divisibilities hold. D0>1 is cube-free, so x³−D0 is irreducible by the rational-root criterion. Both D0 and J are at most 4,954,950.

The 586 cases yield 1,172 signed equations in 231 fields. We ran official PARI/GP 2.17.4, built from the [pinned release](https://pari.math.u-bordeaux1.fr/download.html), SHA256 02651d99c391007d384b3fadbc20abc6916b77036f9e496c99e9ce8688ca4b53. The [documented unconditional option](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html) `thueinit(P,1)` and `thue` return the complete signed integer lists. Shards are the sorted distinct D0 values sliced by index modulo eight; no field occurs twice. The independent verifier checked all eight exact EOF markers, all 231 group and 1,172 equation records, 842 signed points and both-sign symmetry. Eight points satisfy positive-coordinate conversion; none gives a 3-full pair. There was no magnitude cutoff. The completeness guarantee is the unconditional PARI algorithm and the cited precedent catalog, not an independent Lean check of either.

Use Python 3, PARI/GP 2.17.4, and pipefail:

    python3 family-thue.py census --family support6
    set -o pipefail
    for i in 0 1 2 3 4 5 6 7; do
        python3 family-thue.py gp --family support6 --shard "$i/8" |
          gp -fq |
          python3 family-thue.py verify --family support6 --shard "$i/8"
    done

The raw shard transcripts and all checksums are included; the only stderr was the normal stack-setting warning. Source only, no executable or third-party input corpus data. No conjecture resolution, end-to-end Lean or priority claim.
