# Cube neighbors with restricted split-prime defect

**Theorem.** Let k ≥ 2 and let N be either k³−1 or k³+1. If every prime p ≡ 1 (mod 3) whose exponent in N is not divisible by 3 belongs to {7,13}, then N is not 3-full. There is no bound on k, and no restriction on the primes p ≠ 1 (mod 3) in the cube-free part of N.

Equivalently, if a positive nontrivial cube has a 3-full neighbor, the neighbor has a split prime other than 7 or 13 whose exponent is not a multiple of three. This is a partial result for the consecutive 3-full variant on the [Erdős #366 problem page](https://www.erdosproblems.com/366), not the primary mixed-exponent question or the general 3-full variant.

## Exact reduction

Put t = k for N = k³−1 and t = −k for N = k³+1, so N = |t³−1|. In the Euclidean domain R = ℤ[ω], where ω²+ω+1=0, the element α = t−ω has norm t²+t+1, and (t−1)Norm(α) = t³−1. For Euclidean division, round the two real coordinates in the lattice basis 1,ω: the norm of the error is at most 3/4. Thus unique factorization holds, and the rational prime types are determined by the factorization of x²+x+1 modulo p: inert for p ≡ 2 mod 3, split for p ≡ 1 mod 3, and ramified at 3.

An inert prime cannot divide α, since that would make its ω coefficient −1 divisible by the rational prime. At a split prime p, at most one prime above p divides α: if both did, p itself would divide α. The exponent of that prime equals the p-adic valuation of Norm(α), since its norm is p. Also gcd(t−1,t²+t+1) divides 3, so this valuation equals the valuation of N at p ≠ 3. The ramified prime ρ = 1−ω has norm 3 and appears with exponent at most one: conjugation takes ρ to an associate, so ρ² dividing α would imply ρ² divides α−conj(α) = ω²−ω, whose norm is 3.

For split p other than 7 and 13, the hypothesis now forces the exponent in α to be a multiple of three. For p=7 or 13, take π=3+ω or 4+ω, respectively; each has the asserted prime norm and is not associate to its conjugate. The latter also follows from the fact that distinct primes above p have distinct residue roots of x²+x+1, and π and its conjugate select the roots −3, 2 modulo 7 or −4, 3 modulo 13. Reducing exponents modulo 3 therefore gives
```
t − ω = K(a + bω)³,
K = ε · ρ^δ · U7 · U13,
ε ∈ {1,ω,ω²}, δ ∈ {0,1},
Up ∈ {1,π,π²,conj(π),conj(π)²}.
```
The remaining unit factor is a cube because the unit group is {±1,±ω,±ω²}. For K = u+vω, equality of the ω coefficients gives the necessary binary cubic equation
```
v a³ + 3(u−v)a²b − 3u ab² + v b³ = −1.
```

## Complete finite calculation

Two direct residue calculations (formula and ring product) eliminate 132 of the 150 distinct multipliers using moduli listed in the source. For each of the remaining 18 forms, v ≠ 0 and the rational-root test rules out a rational root; each input is therefore an irreducible cubic. The generated input solves all 18 equations with official PARI/GP 2.17.4 and `thueinit(P,1)`, the unconditional option in the [PARI manual](https://pari.math.u-bordeaux.fr/dochtml/html/General_number_fields.html). No heuristic search bound is used.

The separate verifier checks all 18 tags, 54 points, exact equation evaluations, ring and norm identities, all end markers, and no trailing output. The 15 recovered signed integers |t|>1 all have a prime of exponent one or two in N = |t³−1|. The checked prime and exponent witnesses are listed in VERIFY.log. This proves the theorem. The finite point completeness relies on PARI's unconditional solver; this is not an end-to-end Lean proof. No publication-priority claim is made.

## Reproduction

With official PARI/GP 2.17.4 and Python 3:

```sh
set -eu
sha256sum -c SOURCE.sha256
python3 cube-neighbor.py census > census.new
python3 cube-neighbor.py gp > input.gp
gp -fq < input.gp > raw.new 2> stderr.new
python3 cube-neighbor.py verify < raw.new > verify.new
diff -u CENSUS.log census.new
diff -u RAW.log raw.new
diff -u VERIFY.log verify.new
grep -F 'Unresolved signed t (missing a low valuation witness) []' verify.new
```

One routine stack-size notice is retained in STDERR.log; no solver error was present.
