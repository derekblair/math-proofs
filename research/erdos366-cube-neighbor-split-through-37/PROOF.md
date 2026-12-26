# Cube neighbors with defect split primes through 37

**Theorem.** Let k ≥ 2 and let N be either k³−1 or k³+1. If every prime p ≡ 1 (mod 3) whose exponent in N is not divisible by 3 belongs to {7,13,19,31,37}, then N is not 3-full. There is no bound on k, and no restriction on the primes p ≠ 1 (mod 3) in the cube-free part of N.

Equivalently, if a positive nontrivial cube has a 3-full neighbor, the neighbor has a split prime outside {7,13,19,31,37} whose exponent is not a multiple of three. This is a partial result for the consecutive 3-full variant on the [Erdős #366 problem page](https://www.erdosproblems.com/366), not the primary mixed-exponent question or the general 3-full variant.

## Exact reduction

Put t = k for N = k³−1 and t = −k for N = k³+1, so N = |t³−1|. In the Euclidean domain R = ℤ[ω], where ω²+ω+1=0, the element α = t−ω has norm t²+t+1, and (t−1)Norm(α) = t³−1. For Euclidean division, round the two real coordinates in the lattice basis 1,ω: the norm of the error is at most 3/4. Thus unique factorization holds, and the rational prime types are determined by the factorization of x²+x+1 modulo p: inert for p ≡ 2 mod 3, split for p ≡ 1 mod 3, and ramified at 3.

An inert prime cannot divide α, since that would make its ω coefficient −1 divisible by the rational prime. At a split prime p, at most one prime above p divides α: if both did, p itself would divide α. The exponent of that prime equals the p-adic valuation of Norm(α), since its norm is p. Also gcd(t−1,t²+t+1) divides 3, so this valuation equals the valuation of N at p ≠ 3. The ramified prime ρ = 1−ω has norm 3 and appears with exponent at most one: conjugation takes ρ to an associate, so ρ² dividing α would imply ρ² divides α−conj(α) = ω²−ω, whose norm is 3.

For split p outside the stated set, the hypothesis now forces the exponent in α to be a multiple of three. For each listed split prime p, select an element π with norm p. The choices in the source can be found by exhaustive integer search; a norm p element and its conjugate generate the two distinct primes above p. Reducing exponents modulo 3 therefore gives
```
t − ω = K(a + bω)³,
K = ε · ρ^δ · ∏_p Up,
ε ∈ {1,ω,ω²}, δ ∈ {0,1},
Up ∈ {1,π,π²,conj(π),conj(π)²}.
```
The remaining unit factor is a cube because the unit group is {±1,±ω,±ω²}. For K = u+vω, equality of the ω coefficients gives the necessary binary cubic equation
```
v a³ + 3(u−v)a²b − 3u ab² + v b³ = −1.
```

## Complete finite calculation

The proof proceeds for the split support set {7,13,19,31,37}; a smaller {7,13,19,31} run is retained as a separate control. The 18,750 distinct multipliers in the main case are independently enumerated as direct factor products and as iterative ring multiplication. Dual exact residue calculations eliminate 18,556. A rational-root test verifies all 194 remaining binary cubics irreducible. Official PARI/GP 2.17.4 with `thueinit(P,1)`, the unconditional option in the [PARI manual](https://pari.math.u-bordeaux.fr/dochtml/html/General_number_fields.html), returned 174 signed points. The exact output checker verifies each tag, point, norm identity, end marker and EOF; it recovers 55 distinct signed bases |t|>1 and gives a prime of valuation one or two in |t³−1| for every base. The witnesses are in VERIFY-37.log. The four-prime control returns 126 points from 86 equations, with all 39 recovered nontrivial signed bases excluded. No heuristic search cutoff on t is used.

This is a support-restricted computer-assisted theorem. Completeness of the returned points relies on PARI; no end-to-end Lean check, statement for the full variant, or priority claim is made.

## Reproduction

With official PARI/GP 2.17.4 and Python 3:
```sh
set -eu
sha256sum -c SOURCE.sha256
for split in 7,13,19,31 7,13,19,31,37; do
  tag=${split##*,}
  python3 cube-neighbor-family.py census --split "$split" > census.new
  python3 cube-neighbor-family.py gp --split "$split" > input.gp
  gp -fq < input.gp > raw.new 2> stderr.new
  python3 cube-neighbor-family.py verify --split "$split" < raw.new > verify.new
  diff -u "CENSUS-$tag.log" census.new
  diff -u "RAW-$tag.log" raw.new
  diff -u "VERIFY-$tag.log" verify.new
done
```
Routine maximum-stack notices are retained in STDERR-{31,37}.log.
