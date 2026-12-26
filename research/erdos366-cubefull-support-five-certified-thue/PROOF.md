# No consecutive 3-full integers with combined cube-defect support in the first five primes

The cube-free part of N is q in the unique positive factorization N=q*a^3 with cube-free q. A 3-full N is exactly one with rad(q) dividing a. The theorem excludes consecutive 3-full positive integers U,V of **any magnitude** when the union of prime divisors of their cube-free parts is a subset of {2,3,5,7,11}. The cube parts may contain any primes. It does not resolve the unrestricted conjecture or prove the computation in Lean.

Consecutive integers are coprime, so every allowed prime is absent or assigned with exact exponent one or two to one of q,r. There are 1,563 unordered assignments after identifying swaps (only q=r=1 is fixed). Both signs of endpoint difference are allowed. Of these, 313 are covered by the [prior certified support-four result](../erdos366-cubefull-support-four-certified-thue/PROOF.md), 306 by the [small cube-free kernel theorem](../erdos366-mordell-small-cube-free-kernels/PROOF.md), and 102 by the signed cube-endpoint theorem from that proof: the only allowed defect prime congruent to one mod three is seven. A further 753 violate exact necessary cube-residue congruences in 61 stated moduli after substituting a=rad(q)*s and b=rad(r)*t. The cube residue sets are sign symmetric, so either endpoint order requires the same condition. Two independent roster implementations (Cartesian digits with sets and recursive five-way tree with cyclic bitsets) agree exactly on all survivors and rejected keys.

For each of the 89 remaining cases choose the orientation giving the smaller cube-free part D0 of D=q*r^2, and write D=D0*d^3. The remaining equations are X^3−D0*Y^3=±r² with X=r*b and Y=d*a. D0>1 and is cube-free, so each polynomial x³−D0 is irreducible; the 89 unordered cases use 41 fields. Both signs are solved, irrespective of the orientation chosen for smaller D0. Reconstruct only positive X,Y with r dividing X and d dividing Y, test the actual consecutive integers, and enforce both rad-divisibilities. These checks do not impose an endpoint-size bound.

The [official PARI/GP 2.17.4](https://pari.math.u-bordeaux1.fr/download.html) build uses the pinned release source SHA256 02651d99c391007d384b3fadbc20abc6916b77036f9e496c99e9ce8688ca4b53 and `thueinit(P,1)`, the [unconditional complete option](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html). The run returned all 178 signed equation lists, with 12 total points and six positive model points after divisibility by r and d; none was a pair of 3-full integers. The independent checker reads exact field/case/end tags, validates every integer point and condition, checks both-sign symmetry, and requires exact final end of transcript. It does not replace PARI's completeness theorem.

Replay using Python 3 and PARI/GP 2.17.4:

    python3 support5-gp-and-verify.py census
    set -o pipefail
    python3 support5-gp-and-verify.py gp | gp -fq | python3 support5-gp-and-verify.py verify

The generated GP input and complete exact solver transcript are included, with version and the ordinary stack-setting warning. No binaries or third-party corpus files. The exact accepted source-paper dependencies are given above, not new conjectures. No end-to-end Lean or priority claim.
